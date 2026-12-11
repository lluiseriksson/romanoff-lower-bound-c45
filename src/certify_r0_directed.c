/*
 * Hardware IEEE-754 Directed-Rounding Enclosure of R_0 and Coprime L_4S Tail (X = 5e8)
 *
 * Compile with: gcc -O2 -frounding-math -fno-fast-math -fopenmp -o certify_r0_directed certify_r0_directed.c -lm
 *
 * Every floating-point division divides ONLY by exact integers (< 2^53), and every
 * addition/multiplication operates on non-negative operands, so setting the x86-64
 * hardware MXCSR rounding mode via fesetround(FE_UPWARD) / fesetround(FE_DOWNWARD)
 * (checked via assert(fegetround() == mode) inside every thread) yields mathematically
 * rigorous outward IEEE-754 upper and lower bounds with ZERO heuristic error margins.
 */
#pragma STDC FENV_ACCESS ON
#include <assert.h>
#include <fenv.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}
static uint64_t powmod(uint64_t base, uint64_t exp, uint64_t m) {
    uint64_t res = 1 % m;
    base %= m;
    while (exp > 0) {
        if (exp & 1) res = mulmod(res, base, m);
        base = mulmod(base, base, m);
        exp >>= 1;
    }
    return res;
}
static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}
static uint64_t mult_ord_2(uint64_t q) {
    uint64_t phi = q - 1, d = phi, tmp = phi;
    for (uint64_t p = 2; p * p <= tmp; p++) {
        if (tmp % p == 0) {
            while (tmp % p == 0) tmp /= p;
            while (d % p == 0 && powmod(2, d / p, q) == 1) d /= p;
        }
    }
    if (tmp > 1) {
        uint64_t p = tmp;
        while (d % p == 0 && powmod(2, d / p, q) == 1) d /= p;
    }
    return d;
}

typedef struct { uint32_t q, oq; } PO;
static int cmp_po_ord(const void *a, const void *b) {
    const PO *x = (const PO *)a, *y = (const PO *)b;
    if (x->oq != y->oq) return (x->oq < y->oq) ? -1 : 1;
    return (x->q < y->q) ? -1 : 1;
}

static void run_dp_directed(const PO *A, uint32_t nA, uint32_t OMAX, int rmode,
                            double *dp, uint32_t *active, uint8_t *in_act,
                            uint32_t *n_act_out, double *delta_out, double *pi_A_out) {
    assert(fesetround(rmode) == 0);
    assert(fegetround() == rmode);
    memset(dp, 0, (OMAX + 1) * sizeof(double));
    memset(in_act, 0, OMAX + 1);
    dp[1] = 1.0;
    active[0] = 1;
    in_act[1] = 1;
    uint32_t n_act = 1;
    double delta = 0.0;
    double pi_A = 1.0;

    uint32_t *new_idx = malloc((OMAX + 1) * sizeof(uint32_t));
    double *new_val = malloc((OMAX + 1) * sizeof(double));

    for (uint32_t i = 0; i < nA; i++) {
        uint32_t q = A[i].q, oq = A[i].oq;
        double inv_q2 = 1.0 / (double)(q - 2);
        pi_A = pi_A * ((double)(q - 1) / (double)(q - 2));
        uint32_t n_new = 0;
        for (uint32_t j = 0; j < n_act; j++) {
            uint32_t o = active[j];
            double contrib = dp[o] * inv_q2;
            uint64_t g = gcd64(o, oq);
            uint64_t lcm = (uint64_t)(o / g) * oq;
            if (lcm <= OMAX) {
                new_idx[n_new] = (uint32_t)lcm;
                new_val[n_new] = contrib;
                n_new++;
            } else {
                delta += contrib;
            }
        }
        for (uint32_t j = 0; j < n_new; j++) {
            uint32_t idx = new_idx[j];
            dp[idx] += new_val[j];
            if (!in_act[idx]) {
                in_act[idx] = 1;
                active[n_act++] = idx;
            }
        }
    }
    free(new_idx);
    free(new_val);
    assert(fegetround() == rmode);
    *n_act_out = n_act;
    *delta_out = delta;
    *pi_A_out = pi_A;
}

static void eval_r0_mode(int rmode, const char *label,
                         const uint32_t *plist, const uint32_t *olist, uint32_t n_primes,
                         const uint32_t *phi, uint32_t H, uint32_t OMAX) {
    assert(fesetround(rmode) == 0);
    assert(fegetround() == rmode);

    PO *A = malloc(50000 * sizeof(PO));
    uint32_t nA = 0;
    for (uint32_t i = 0; i < n_primes; i++)
        if (olist[i] <= H) { A[nA].q = plist[i]; A[nA].oq = olist[i]; nA++; }
    qsort(A, nA, sizeof(PO), cmp_po_ord);

    double *dp = malloc((OMAX + 1) * sizeof(double));
    uint32_t *active = malloc((OMAX + 1) * sizeof(uint32_t));
    uint8_t *in_act = malloc(OMAX + 1);
    uint32_t n_act;
    double delta, pi_A;
    run_dp_directed(A, nA, OMAX, rmode, dp, active, in_act, &n_act, &delta, &pi_A);

    double R0_a = 0.0;
    double *HA = calloc(OMAX + 1, sizeof(double));
    for (uint32_t j = 0; j < n_act; j++) {
        uint32_t o = active[j];
        double v = dp[o] / (double)o;
        R0_a += v;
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
        if (olist[i] > H) rp = rp * ((double)(plist[i] - 1) / (double)(plist[i] - 2));
    }
    double pi_B = rp;

    int max_t = omp_get_max_threads();
    double *loc_b = calloc(max_t, sizeof(double));
    double *loc_c1 = calloc(max_t, sizeof(double));

    #pragma omp parallel
    {
        assert(fesetround(rmode) == 0);
        assert(fegetround() == rmode);
        int tid = omp_get_thread_num();
        double sb = 0.0, sc1 = 0.0;
        #pragma omp for schedule(dynamic, 16384)
        for (uint32_t i = 0; i < n_primes; i++) {
            uint32_t oq = olist[i];
            if (oq <= H) continue;
            uint32_t q = plist[i];
            double gA = 0.0;
            for (uint32_t d = 1; (uint64_t)d * d <= oq; d++) {
                if (oq % d == 0) {
                    if (d <= OMAX && HA[d] > 0.0) gA += (double)phi[d] * HA[d];
                    uint32_t d2 = oq / d;
                    if (d2 != d && d2 <= OMAX && HA[d2] > 0.0) gA += (double)phi[d2] * HA[d2];
                }
            }
            /* Divide ONLY by exact integers (< 2^53) so direction is 100% monotone! */
            double wq = (gA / (double)(q - 2)) / (double)oq;
            sb += wq;
            sc1 += wq * (pref_prod[i] - 1.0);
        }
        assert(fegetround() == rmode);
        loc_b[tid] = sb;
        loc_c1[tid] = sc1;
    }

    assert(fesetround(rmode) == 0);
    double R0_b = 0.0, R0_c1 = 0.0;
    for (int t = 0; t < max_t; t++) {
        R0_b += loc_b[t];
        R0_c1 += loc_c1[t];
    }
    double EA_PiB = ((delta * pi_A) * pi_B) / (double)OMAX;
    double sum_ab = R0_a + R0_b;
    double sum_finite_ub = (sum_ab + R0_c1) + EA_PiB;
    assert(fegetround() == rmode);

    printf("[%s] n_act=%u | R0_a=%.15f | R0_b=%.15f | R0_a+b=%.15f\n",
           label, n_act, R0_a, R0_b, sum_ab);
    printf("[%s] R0_c1=%.15e | EA_PiB=%.15e | finite_sum=%.15f\n",
           label, R0_c1, EA_PiB, sum_finite_ub);
    fflush(stdout);

    free(A); free(dp); free(active); free(in_act); free(HA);
    free(pref_prod); free(loc_b); free(loc_c1);
}

int main(void) {
    const uint32_t X = 500000000u;
    const uint32_t H = 1200u;
    const uint32_t OMAX = 2000000u;

    uint8_t *comp = calloc(X / 2 + 2, 1);
    for (uint32_t i = 3; (uint64_t)i * i <= X; i += 2) {
        if (!comp[i >> 1]) {
            for (uint64_t j = (uint64_t)i * i; j <= X; j += 2 * i) comp[j >> 1] = 1;
        }
    }
    uint32_t n_primes = 0;
    for (uint32_t i = 3; i <= X; i += 2) if (!comp[i >> 1]) n_primes++;
    uint32_t *plist = malloc(n_primes * sizeof(uint32_t));
    uint32_t *olist = malloc(n_primes * sizeof(uint32_t));
    uint32_t idx = 0;
    for (uint32_t i = 3; i <= X; i += 2) if (!comp[i >> 1]) plist[idx++] = i;
    free(comp);

    #pragma omp parallel for schedule(dynamic, 16384)
    for (uint32_t i = 0; i < n_primes; i++) olist[i] = (uint32_t)mult_ord_2(plist[i]);

    uint32_t *phi = malloc((OMAX + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= OMAX; i++) phi[i] = i;
    for (uint32_t i = 2; i <= OMAX; i++)
        if (phi[i] == i)
            for (uint32_t j = i; j <= OMAX; j += i) phi[j] -= phi[j] / i;

    printf("Sieved %u odd primes <= %u.\n", n_primes, X); fflush(stdout);
    eval_r0_mode(FE_DOWNWARD, "FE_DOWNWARD", plist, olist, n_primes, phi, H, OMAX);
    eval_r0_mode(FE_UPWARD,   "FE_UPWARD  ", plist, olist, n_primes, phi, H, OMAX);

    free(plist); free(olist); free(phi);
    return 0;
}
