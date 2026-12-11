#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t)((__uint128_t)a * b % m); }
static inline uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r;
}
static inline uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
static uint64_t mult_ord_2(uint64_t q) {
    uint64_t d = q - 1, t = q - 1;
    for (uint64_t p = 2; p * p <= t; p++) {
        if (t % p == 0) {
            while (t % p == 0) t /= p;
            while (d % p == 0 && powmod(2, d / p, q) == 1) d /= p;
        }
    }
    if (t > 1 && powmod(2, d / t, q) == 1) d /= t;
    return d;
}

typedef struct { uint32_t q; uint32_t oq; } PO;
static int cmp_po_ord(const void *a, const void *b) {
    const PO *x = a, *y = b;
    if (x->oq != y->oq) return (x->oq < y->oq) ? -1 : 1;
    return (x->q < y->q) ? -1 : 1;
}

// 71-PRIME PURE 4-SLICE MODULUS L_4S:
// 34 core-4S primes with ord | P_BASE = 64 * 9 * 25 * 7 * 11 * 13 * 17 = 245044800:
//   H_16 (ord|64,  5p): 3, 5, 17, 257, 641
//   H_9  (ord|36,  6p): 7, 13, 73, 19, 37, 109
//   H_25 (ord|100, 5p): 31, 11, 41, 601, 251
//   H_7  (ord|28,  4p): 127, 43, 29, 113
//   H_11 (ord|44,  5p): 23, 89, 683, 397, 2113
//   H_13 (ord|52,  5p): 8191, 2731, 53, 157, 1613
//   H_17 (ord|68,  4p): 131071, 43691, 137, 953
// 9 4-slice coprime-factor primes (folded into cop_mult with m_p = 3 each):
//   H_19 (ord|76,  3p): 524287(19), 229(76), 457(76) -> max removed per 4-slice <= 3 => 19/16
//   H_23 (ord|92,  3p): 47(23), 178481(23), 277(92)  -> max removed per 4-slice <= 3 => 23/20
//   H_47 (ord|94,  3p): 2351(47), 4513(47), 283(94)  -> max removed per 4-slice <= 3 => 47/44
// 28 pure prime-order coprime primes across 21 clusters:
//   29(3), 37(1), 41(1), 43(2), 53(1), 73(1), 79(1), 83(1), 97(1), 113(1), 131(1),
//   179(2), 191(1), 233(1), 239(3), 251(1), 359(1), 419(1), 431(2), 443(1), 491(1)
static const uint32_t L_ALL[] = {
    3, 5, 17, 257, 641,
    7, 13, 73, 19, 37, 109,
    31, 11, 41, 601, 251,
    127, 43, 29, 113,
    23, 89, 683, 397, 2113,
    8191, 2731, 53, 157, 1613,
    131071, 43691, 137, 953,
    524287, 229, 457,
    47, 178481, 277,
    2351, 4513, 283,
    233, 1103, 2089, 223, 13367, 431, 9719, 6361, 439, 2687, 167, 11447, 3391, 263,
    359, 1433, 383, 1399, 479, 1913, 5737, 503, 719, 839, 863, 3449, 887, 983
};
static const int N_L = sizeof(L_ALL) / sizeof(L_ALL[0]);

static const uint32_t COP_ORDERS[] = {
    19, 23, 47,
    29, 37, 41, 43, 53, 73, 79, 83, 97, 113, 131, 179, 191, 233, 239, 251, 359, 419, 431, 443, 491
};
static const uint32_t COP_COUNTS[] = {
     3,  3,  3,
     3,  1,  1,  2,  1,  1,  1,  1,  1,   1,   1,   2,   1,   1,   3,   1,   1,   1,   2,   1,   1
};
static const int N_COP_ORD = sizeof(COP_ORDERS) / sizeof(COP_ORDERS[0]);
static const uint32_t P_BASE = 245044800; // 64 * 9 * 25 * 7 * 11 * 13 * 17

static inline int in_L(uint32_t q) {
    for (int i = 0; i < N_L; i++) if (L_ALL[i] == q) return 1;
    return 0;
}

static inline double cop_mult(uint64_t o) {
    double f = 1.0;
    for (int i = 0; i < N_COP_ORD; i++) {
        uint32_t p = COP_ORDERS[i];
        if (o % p == 0) f *= (double)p / (double)(p - COP_COUNTS[i]);
    }
    return f;
}

static void run_dp(const PO *A, uint32_t nA, uint32_t OMAX,
                   double *dp, uint32_t *active, uint8_t *in_act, uint32_t *out_n_act,
                   double *out_delta, double *out_piA) {
    memset(dp, 0, (OMAX + 1) * sizeof(double));
    memset(in_act, 0, OMAX + 1);
    dp[1] = 1.0; active[0] = 1; in_act[1] = 1;
    uint32_t n_act = 1;
    double delta_stopped = 0.0, pi_A = 1.0;
    for (uint32_t i = 0; i < nA; i++) {
        uint32_t q = A[i].q, oq = A[i].oq;
        double w = 1.0 / (double)(q - 2);
        pi_A *= (double)(q - 1) / (double)(q - 2);
        uint32_t cur_n = n_act;
        double *snap = malloc(cur_n * sizeof(double));
        for (uint32_t j = 0; j < cur_n; j++) snap[j] = dp[active[j]];
        for (uint32_t j = 0; j < cur_n; j++) {
            uint32_t o = active[j];
            uint64_t g = gcd64(o, oq);
            uint64_t no = (uint64_t)o / g * oq;
            double add = snap[j] * w;
            if (no <= OMAX) {
                dp[no] += add;
                if (!in_act[no]) { in_act[no] = 1; active[n_act++] = (uint32_t)no; }
            } else {
                delta_stopped += add;
            }
        }
        free(snap);
    }
    *out_n_act = n_act; *out_delta = delta_stopped; *out_piA = pi_A;
}

int main(void) {
    // Verify all 71 primes and uniqueness
    for (int i = 0; i < N_L; i++)
        for (int j = i + 1; j < N_L; j++)
            if (L_ALL[i] == L_ALL[j]) { fprintf(stderr, "DUP %u\n", L_ALL[i]); return 1; }
    for (int i = 0; i < N_COP_ORD; i++)
        if (gcd64(COP_ORDERS[i], P_BASE) != 1) { fprintf(stderr, "NOT COP %u\n", COP_ORDERS[i]); return 1; }
    for (int i = 0; i < 34; i++) {
        uint64_t oq = mult_ord_2(L_ALL[i]);
        if (P_BASE % oq != 0) { fprintf(stderr, "BASE FAIL %u ord %lu\n", L_ALL[i], (unsigned long)oq); return 1; }
    }
    printf("Verified all %d primes (34 base + 9 4S-cop + 28 1S-cop)! P_BASE=%u\n", N_L, P_BASE);
    fflush(stdout);

    const uint32_t X = 500000000;
    const uint32_t H = 1200;
    const uint32_t OMAX = 2000000;

    uint32_t half = X / 2 + 1;
    uint8_t *comp = calloc((half + 7) / 8, 1);
    #define IS_COMP(idx) ((comp[(idx) >> 3] >> ((idx) & 7)) & 1)
    #define SET_COMP(idx) (comp[(idx) >> 3] |= (uint8_t)(1u << ((idx) & 7)))
    for (uint32_t i = 1; (uint64_t)(2*i+1)*(2*i+1) <= X; i++)
        if (!IS_COMP(i)) {
            uint32_t p = 2*i + 1;
            for (uint64_t j = (uint64_t)p * p; j <= X; j += 2*p) SET_COMP(j >> 1);
        }
    uint32_t n_primes = 0;
    for (uint32_t i = 1; 2*i + 1 <= X; i++) if (!IS_COMP(i)) n_primes++;
    uint32_t *plist = malloc(n_primes * sizeof(uint32_t));
    uint32_t *olist = malloc(n_primes * sizeof(uint32_t));
    uint32_t idx = 0;
    for (uint32_t i = 1; 2*i + 1 <= X; i++) if (!IS_COMP(i)) plist[idx++] = 2*i + 1;
    free(comp);

    #pragma omp parallel for schedule(dynamic, 16384)
    for (uint32_t i = 0; i < n_primes; i++) olist[i] = (uint32_t)mult_ord_2(plist[i]);
    printf("Sieved %u primes and computed orders.\n", n_primes); fflush(stdout);

    uint32_t *phi = malloc((OMAX + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= OMAX; i++) phi[i] = i;
    for (uint32_t i = 2; i <= OMAX; i++)
        if (phi[i] == i)
            for (uint32_t j = i; j <= OMAX; j += i) phi[j] -= phi[j] / i;

    uint32_t divs[1200]; int n_divs = 0;
    for (uint32_t d = 1; (uint64_t)d * d <= P_BASE; d++) {
        if (P_BASE % d == 0) {
            divs[n_divs++] = d;
            if (d * d != P_BASE) divs[n_divs++] = P_BASE / d;
        }
    }
    for (int i = 0; i < n_divs; i++)
        for (int j = i + 1; j < n_divs; j++)
            if (divs[i] > divs[j]) { uint32_t t = divs[i]; divs[i] = divs[j]; divs[j] = t; }

    PO *A_cop = malloc(50000 * sizeof(PO));
    uint32_t nA_cop = 0;
    for (uint32_t i = 0; i < n_primes; i++)
        if (olist[i] <= H && !in_L(plist[i])) { A_cop[nA_cop].q = plist[i]; A_cop[nA_cop].oq = olist[i]; nA_cop++; }
    qsort(A_cop, nA_cop, sizeof(PO), cmp_po_ord);

    double *dp = malloc((OMAX + 1) * sizeof(double));
    uint32_t *active = malloc((OMAX + 1) * sizeof(uint32_t));
    uint8_t *in_act = malloc(OMAX + 1);
    uint32_t n_act_c; double delta_c, pi_Ac;
    run_dp(A_cop, nA_cop, OMAX, dp, active, in_act, &n_act_c, &delta_c, &pi_Ac);
    double E_Ac = delta_c * pi_Ac / (double)OMAX;

    double Bg_eff[1200]; memset(Bg_eff, 0, sizeof(Bg_eff));
    double R0_a_cop = 0.0, R0_a_eff = 0.0;
    for (uint32_t j = 0; j < n_act_c; j++) {
        uint32_t o = active[j];
        double v = dp[o] / (double)o;
        R0_a_cop += v;
        double cm = cop_mult(o);
        R0_a_eff += v * cm;
        uint32_t g = (uint32_t)gcd64(o, P_BASE);
        int lo = 0, hi = n_divs - 1;
        while (lo < hi) { int mid = (lo + hi) >> 1; if (divs[mid] < g) lo = mid + 1; else hi = mid; }
        Bg_eff[lo] += (double)g * v * cm;
    }
    printf("Class (a) done: n_act_c=%u, n_divs=%d, R0_a_cop=%.12f, R0_a_eff=%.12f\n", n_act_c, n_divs, R0_a_cop, R0_a_eff);
    fflush(stdout);

    double *HA = calloc(OMAX + 1, sizeof(double));
    for (uint32_t j = 0; j < n_act_c; j++) {
        uint32_t o = active[j];
        double v = dp[o] / (double)o;
        for (uint32_t d = 1; (uint64_t)d * d <= o; d++) {
            if (o % d == 0) {
                HA[d] += v;
                uint32_t d2 = o / d;
                if (d2 != d) HA[d2] += v;
            }
        }
    }

    double *pref_prod = malloc(n_primes * sizeof(double));
    double rp = 1.0;
    for (uint32_t i = 0; i < n_primes; i++) {
        pref_prod[i] = rp;
        if (olist[i] > H && !in_L(plist[i])) rp *= (double)(plist[i] - 1) / (double)(plist[i] - 2);
    }
    double run_prod_Bc = rp;

    double R0_b_cop = 0.0, C1_ub_cop = 0.0;
    #pragma omp parallel for schedule(dynamic, 16384) reduction(+:R0_b_cop, C1_ub_cop)
    for (uint32_t i = 0; i < n_primes; i++) {
        uint32_t oq = olist[i];
        if (oq <= H) continue;
        uint32_t q = plist[i];
        if (in_L(q)) continue;
        double gA = 0.0;
        for (uint32_t d = 1; (uint64_t)d * d <= oq; d++) {
            if (oq % d == 0) {
                if (d <= OMAX && HA[d] > 0.0) gA += (double)phi[d] * HA[d];
                uint32_t d2 = oq / d;
                if (d2 != d && d2 <= OMAX && HA[d2] > 0.0) gA += (double)phi[d2] * HA[d2];
            }
        }
        double wq = gA / ((double)(q - 2) * (double)oq);
        R0_b_cop += wq;
        C1_ub_cop += wq * (pref_prod[i] - 1.0);
    }
    double E_Ac_all = E_Ac * run_prod_Bc;
    double sum_4 = 0.0, sum_4_g = 0.0, sum_not4 = 0.0, sum_not4_g = 0.0;
    for (int i = 0; i < n_divs; i++) {
        if (4 % divs[i] == 0) { sum_4 += Bg_eff[i]; sum_4_g += Bg_eff[i] / divs[i]; }
        else { sum_not4 += Bg_eff[i]; sum_not4_g += Bg_eff[i] / divs[i]; }
    }
    printf("=== 71-PRIME 4-SLICE L_4S DONE (P_BASE = %u, %d divs) ===\n", P_BASE, n_divs);
    printf("  R0_a_cop   = %.12f | R0_a_eff = %.12f\n", R0_a_cop, R0_a_eff);
    printf("  R0_b_cop   = %.6e | C1_ub_cop = %.6e | E_Ac_all = %.6e\n", R0_b_cop, C1_ub_cop, E_Ac_all);
    printf("  Bg_eff(g|4)  sum = %.10f | sum(Bg/g) = %.10f\n", sum_4, sum_4_g);
    printf("  Bg_eff(g!|4) sum = %.10f | sum(Bg/g) = %.6e\n", sum_not4, sum_not4_g);

    FILE *fp = fopen("/srv/work/pc-main/romanoff-lower-bound-c45/data/r0_and_bg_4s_71p_5e8.json", "w");
    fprintf(fp, "{\n");
    fprintf(fp, "  \"X\": %u, \"H\": %u, \"OMAX\": %u, \"P_BASE\": %u, \"N_L\": %d,\n", X, H, OMAX, P_BASE, N_L);
    fprintf(fp, "  \"R0_a_cop\": %.15f, \"R0_a_eff\": %.15f,\n", R0_a_cop, R0_a_eff);
    fprintf(fp, "  \"R0_b_cop\": %.15e, \"C1_ub_cop\": %.15e, \"E_Ac_all\": %.15e,\n", R0_b_cop, C1_ub_cop, E_Ac_all);
    fprintf(fp, "  \"Pi_Ac\": %.12f, \"Pi_Bc\": %.12f,\n", pi_Ac, run_prod_Bc);
    fprintf(fp, "  \"Bg_eff\": {\n");
    for (int i = 0; i < n_divs; i++) {
        fprintf(fp, "    \"%u\": %.15e%s\n", divs[i], Bg_eff[i], (i + 1 < n_divs) ? "," : "");
    }
    fprintf(fp, "  }\n}\n");
    fclose(fp);
    printf("Saved data/r0_and_bg_4s_71p_5e8.json!\n");
    free(A_cop); free(dp); free(active); free(in_act); free(HA); free(phi); free(pref_prod); free(plist); free(olist);
    return 0;
}
