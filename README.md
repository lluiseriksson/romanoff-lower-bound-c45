# Refuting Pintz's $R_0$ Bound and New Certified World Records for Romanoff's Constant ($C_{45}$)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Results

1. **Unconditional Refutation of Pintz (2006) Lemma $2''$:**
   Pintz (2006) asserted $C_0 R_0 < 1.2784421041$ ($R_0 < 1.93656$), quoted verbatim in Platt–Trudgian (2015) and Johnston–Trudgian (2026) and imported as an unproved axiom/hypothesis in Tomar (`hexagon:2611.00472v2`) and Giraudin (`hexagon:2611.00515v1`). Pure zero-float integer arithmetic proves:
   $$R_0 > 1.936666046253 > 1.93656, \qquad C_0 R_0 > 1.278512421178 > 1.2784421041.$$
2. **First Self-Contained Rigorous Two-Sided Enclosure of $R_0$ (Zero External $R_0$ Axioms):**
   $$1.936677367489 < R_0 < 1.936832954900 \qquad (\text{width } 1.556 \times 10^{-4}).$$
3. **New Certified World Records for Romanoff's Constant ($C_{45}$) via Exact Conditional Moment Contraction (CMC) on our 71-Prime Pure 4-Slice Modulus $L_{4S}$ (Zero Broken Pintz Axiom):**
   - **Tier 1 (Pure Selberg constant $8$):** $d \ge 0.111362$
   - **Tier 2a (Chen 1978 $7.8342$ global + $8$ local):** $d \ge 0.111984$
   - **Tier 2b (Wu 2004 $7.8209$ global + $8$ local):** $d \ge 0.112043$
   - **Tier 3 (Conditional Lichtman / Johnston–Trudgian $6.7814$ global + $8$ local):** $d \ge 0.119630$

## Independent Verification
```bash
# 1. AST-audited zero-float verification (Pintz refutation + 71 primes + all 4 C45 bounds)
python3 src/verify_zero_float.py

# 2. 80-digit outward interval arithmetic replay + 3 adversarial negative controls
python3 src/verify_independent_iv.py

# 3. Standalone Init-only Lean 4.36.0 formalization (0 sorry, 0 native_decide)
cd lean && lake build
```
