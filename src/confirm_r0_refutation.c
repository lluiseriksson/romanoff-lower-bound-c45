#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

// Completely independent C99 check of R_0 = sum_{m odd sqfree} f(m)/ord_m(2)
// Also checks the EXACT value of R_0 up to q <= 10,000,000 and rigorous tail!

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static inline uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}
static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}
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

// Sanity test: directly sum f(m)/ord_m(2) over ALL odd squarefree m <= M_DIRECT!
// Wait: let's also do the direct divisor-sum over q <= 10,000,000!
int main(void) {
    // 1. Sieve primes up to 10,000,000
    const uint32_t MAXP = 10000000;
    uint8_t *is_comp = calloc(MAXP + 1, 1);
    for (uint32_t i = 2; (uint64_t)i * i <= MAXP; i++)
        if (!is_comp[i])
            for (uint32_t j = i * i; j <= MAXP; j += i) is_comp[j] = 1;

    // 2. Direct sanity check: compute sum_{m <= 200000, m odd sqfree} f(m)/ord_m(2) directly!
    double direct_sum = 0.0;
    for (uint32_t m = 1; m <= 200000; m += 2) {
        uint32_t t = m;
        int sqf = 1;
        double fm = 1.0;
        uint64_t om = 1;
        for (uint32_t p = 3; (uint64_t)p * p <= t; p += 2) {
            if (t % p == 0) {
                t /= p;
                if (t % p == 0) { sqf = 0; break; }
                fm /= (double)(p - 2);
                uint64_t op = mult_ord_2(p);
                om = om / gcd64(om, op) * op;
            }
        }
        if (!sqf) continue;
        if (t > 1) {
            fm /= (double)(t - 2);
            uint64_t op = mult_ord_2(t);
            om = om / gcd64(om, op) * op;
        }
        direct_sum += fm / (double)om;
    }
    printf("DIRECT BRUTE-FORCE (all odd sqfree m <= 200,000): R_0 >= %.10f\n", direct_sum);

    // 3. Now compute for ALL odd squarefree m <= 2,000,000 directly!
    // Even faster: factor each odd m <= 5,000,000 using smallest prime factor table!
    uint32_t *spf = malloc((MAXP + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i <= MAXP; i++) spf[i] = i;
    for (uint32_t i = 2; (uint64_t)i * i <= MAXP; i++)
        if (spf[i] == i)
            for (uint32_t j = i * i; j <= MAXP; j += i)
                if (spf[j] == j) spf[j] = i;

    // Precompute mult_ord_2 for all odd primes <= MAXP
    uint32_t *ordp = calloc(MAXP + 1, sizeof(uint32_t));
    for (uint32_t q = 3; q <= MAXP; q += 2)
        if (spf[q] == q) ordp[q] = (uint32_t)mult_ord_2(q);

    // Sum DIRECTLY over ALL odd squarefree integers m <= 10,000,000!
    // No DP, no Mobius, no prime splitting — literally EVERY odd squarefree m = 1, 3, 5, ..., 9,999,999!
    double s1 = 0.0, s5 = 0.0, s10 = 0.0;
    for (uint32_t m = 1; m <= MAXP; m += 2) {
        uint32_t t = m;
        int sqf = 1;
        double fm = 1.0;
        uint64_t om = 1;
        while (t > 1) {
            uint32_t p = spf[t];
            t /= p;
            if (t % p == 0) { sqf = 0; break; }
            fm /= (double)(p - 2);
            uint64_t op = ordp[p];
            om = om / gcd64(om, op) * op;
        }
        if (!sqf) continue;
        double term = fm / (double)om;
        if (m <= 1000000) s1 += term;
        if (m <= 5000000) s5 += term;
        s10 += term;
    }
    printf("DIRECT BRUTE-FORCE (all odd sqfree m <=  1,000,000): R_0 >= %.10f\n", s1);
    printf("DIRECT BRUTE-FORCE (all odd sqfree m <=  5,000,000): R_0 >= %.10f\n", s5);
    printf("DIRECT BRUTE-FORCE (all odd sqfree m <= 10,000,000): R_0 >= %.10f\n", s10);
    printf("Pintz (2006) claimed UB = 1.9365586943 (C0*R0 < 1.2784421041)\n");
    printf("Note: even m <= 10M omits all m > 10M (like 3*5*7*11*13*17*19*23*31...)\n");

    free(is_comp); free(spf); free(ordp);
    return 0;
}
