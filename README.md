# Refuting Pintz's $R_0$ Bound and New Certified Lower Bounds for Romanoff's Constant ($C_{45}$)

**AIRR Canonical Preprint:** [`ARR-2026-67SVA6J4588YQS5T`](https://airr.science/papers/ARR-2026-67SVA6J4588YQS5T/) (v1)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results

1. **Unconditional Refutation of Pintz (2006) Lemma $2''$:**
   Pintz (2006) asserted $C_0 R_0 < 1.2784421041$ ($R_0 < 1.93656$), quoted verbatim in Platt–Trudgian (2015) and Johnston–Trudgian (2026) and imported as an unproved axiom/hypothesis in Tomar (`hexagon:2611.00472v2`) and Giraudin (`hexagon:2611.00515v1`). Pure zero-float integer arithmetic proves:
   $$R_0 > 1.936666046253 > 1.93656, \qquad C_0 R_0 > 1.278512421178 > 1.2784421041.$$
2. **First Self-Contained Rigorous Two-Sided Enclosure of $R_0$ (Zero External $R_0$ Axioms, Hardware IEEE-754 Directed Rounding `FE_DOWNWARD`/`FE_UPWARD` + 50-Digit `mpmath.iv`):**
   $$1.936677367451 < R_0 < 1.936832955 < 1.936834 \qquad (\text{width } 1.556 \times 10^{-4},\ \text{hardware rounding spread } 1.00 \times 10^{-10}).$$
3. **New Certified Lower Bounds for Romanoff's Constant ($C_{45}$) via Exact Conditional Moment Contraction (CMC) on our 71-Prime Pure 4-Slice Modulus $L_{4S}$ (Zero Broken Pintz Axiom):**
   - **Tier 1 (Completely unconditional, pure Selberg constant $8$):** $d \ge 0.111362$
   - **Tier 2a (Under uniform-in-shift $(U_{7.8342})$ Chen 1978 + local $8$):** $d \ge 0.111984$
   - **Tier 2b (Under uniform-in-shift $(U_{7.8209})$ Wu 2004 + local $8$):** $d \ge 0.112043$
   - **Tier 3 (Conditional on Lichtman / Johnston–Trudgian $(U_{6.7814})$ + local $8$):** $d \ge 0.119630$

## Independent Verification
```bash
# 1. AST-audited zero-float verification (Pintz refutation + 71 primes + all 4 C45 bounds)
python3 src/verify_zero_float.py

# 2. 80-digit outward interval arithmetic replay + 3 adversarial negative controls
python3 src/verify_independent_iv.py

# 3. Standalone Init-only Lean 4.36.0 formalization (0 sorry, 0 native_decide)
cd lean && lake build
```
