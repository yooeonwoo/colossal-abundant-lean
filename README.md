# Infinitude of Colossally Abundant Numbers in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Alaoglu–Erdős (1944), matching `ColossallyAbundantNumber.infinite_colossallyAbundant` from `google-deepmind/formal-conjectures`: infinitely many integers $n > 1$ maximize $\sigma_1(k) / k^{1 + \varepsilon}$ over all $k > 1$ for some $\varepsilon > 0$.

## Proof Overview

1. **Multiplicative power-law bound:** Using $\sigma_1(p^a) / p^a \le 1 + 2/p$ and splitting prime factors at $P = \max(3, \lceil 2/\delta \rceil)$ gives $\sigma_1(k) / k \le C_\delta k^\delta$ for every $\delta > 0$.
2. **Existence of global maximizers:** Taking $\delta = \varepsilon / 2$ yields an explicit cutoff $K$ beyond which $\sigma_1(k)/k^{1+\varepsilon} \le \sigma_1(2)/2^{1+\varepsilon}$, so the global maximum is attained in $[2, K]$.
3. **Unboundedness and infinitude:** Injecting $j \mapsto m! / (j + 1)$ into $(m!).\mathrm{divisors}$ and using Oresme's harmonic bound gives arbitrarily large $\sigma_1((2^t)!) / (2^t)!$; picking an explicit $\varepsilon > 0$ forces any global maximizer $n$ to exceed any prescribed bound $M$.

## References

- Leon Alaoglu and Paul Erdős (1944), *On highly composite and similar numbers*, Trans. Amer. Math. Soc. 56, 448–469, DOI: `10.1090/S0002-9947-1944-0011087-2`.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
