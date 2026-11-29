/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace ColossallyAbundantNumber

open scoped ArithmeticFunction.sigma

/-- `IsColossallyAbundant n` holds when $n > 1$ maximizes $\sigma_1(k) / k^{1+\varepsilon}$ across
all $k > 1$ at some real exponent $\varepsilon > 0$. -/
def IsColossallyAbundant (n : ℕ) : Prop :=
  1 < n ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- Infinitely many integers satisfy `IsColossallyAbundant` [AE44]. -/
theorem infinite_colossallyAbundant :
    {n : ℕ | IsColossallyAbundant n}.Infinite := by
  sorry

end ColossallyAbundantNumber
