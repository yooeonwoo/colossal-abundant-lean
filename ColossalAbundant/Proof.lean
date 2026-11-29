/-
Copyright 2026 Eonwoo Yoo.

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

public import ColossalAbundant.Defs
import Mathlib

/-!
# Infinitude of Colossally Abundant Numbers

Proof of `ColossallyAbundantNumber.infinite_colossallyAbundant` (Alaoglu–Erdős 1944).
-/

namespace ColossalAbundantProof

open ColossallyAbundantNumber
open scoped ArithmeticFunction.sigma

/-- Product over a subset of a finset is at most the product over the whole finset when
the subset factors are nonnegative and the extra factors are at least `1`. -/
private lemma prod_le_prod_of_subset_of_one_le {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hf1 : ∀ x ∈ t \ s, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := by
    calc
      (1 : ℝ) = ∏ _ ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ ∏ x ∈ t \ s, f x := Finset.prod_le_prod₀ (fun _ _ => by norm_num) hf1
  have h0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg hf0
  nlinarith

/-- For any prime `p` and exponent `a`, `σ₁(p^a) / p^a ≤ 1 + 2 / p`. -/
private lemma sigma_prime_pow_div_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ) ≤ 1 + 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ a := pow_pos hp_pos a
  have hsig_eq : (σ 1 (p ^ a) : ℝ) = ∑ i ∈ Finset.range (a + 1), (p : ℝ) ^ i := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simp
  have hgeom : (σ 1 (p ^ a) : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ (a + 1) - 1 := by
    rw [hsig_eq, geom_sum_mul]
  have hle1 : (σ 1 (p ^ a) : ℝ) ≤ (p : ℝ) ^ (a + 1) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hpm1_pos]
    linarith
  have hle2 : (σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [Nat.cast_pow, div_le_iff₀ hpa_pos]
    calc
      (σ 1 (p ^ a) : ℝ) ≤ (p : ℝ) ^ (a + 1) / ((p : ℝ) - 1) := hle1
      _ = (p : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ a := by
        rw [pow_succ']
        ring
  have hle3 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
    have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ ((p : ℝ) + 2) / (p : ℝ) := by
      rw [div_le_div_iff₀ hpm1_pos hp_pos]
      nlinarith
    calc
      (p : ℝ) / ((p : ℝ) - 1) ≤ ((p : ℝ) + 2) / (p : ℝ) := h1
      _ = 1 + 2 / (p : ℝ) := by field_simp
  exact le_trans hle2 hle3

/-- Multiplicative upper bound: for `k ≠ 0`, `σ₁(k) / k ≤ ∏ p ∈ k.primeFactors, (1 + 2 / p)`. -/
private lemma sigma_div_le_prod_primeFactors {k : ℕ} (hk : k ≠ 0) :
    (σ 1 k : ℝ) / (k : ℝ) ≤ ∏ p ∈ k.primeFactors, (1 + 2 / (p : ℝ)) := by
  have hk_prod : ∏ p ∈ k.primeFactors, p ^ (k.factorization p) = k := by
    have h := Nat.prod_factorization_pow_eq_self hk
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hcop : (k.primeFactors : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p ^ (k.factorization p)) (q ^ (k.factorization q))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hsig_prod : σ 1 k = ∏ p ∈ k.primeFactors, σ 1 (p ^ (k.factorization p)) := by
    conv_lhs => rw [← hk_prod]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod
      (fun p => p ^ (k.factorization p)) k.primeFactors hcop
  have hdiv : (σ 1 k : ℝ) / (k : ℝ) =
      ∏ p ∈ k.primeFactors, ((σ 1 (p ^ (k.factorization p)) : ℝ) /
        ((p ^ (k.factorization p) : ℕ) : ℝ)) := by
    rw [hsig_prod]
    conv_lhs => arg 2; rw [← hk_prod]
    rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hdiv]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
  exact sigma_prime_pow_div_le (Nat.prime_of_mem_primeFactors hp) (k.factorization p)

/-- For every `δ > 0`, there exists `C ≥ 0` such that `σ₁(k) / k ≤ C * k ^ δ` for all `k ≥ 1`. -/
private lemma exists_bound_sigma_div_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (σ 1 k : ℝ) / (k : ℝ) ≤ C * (k : ℝ) ^ δ := by
  let P : ℕ := max 3 ⌈2 / δ⌉₊
  have hP3 : 3 ≤ P := le_max_left _ _
  have hP_ge : 2 / δ ≤ (P : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 3 _)
  let C : ℝ := ∏ p ∈ Finset.range (P + 1), (1 + 2 / (p : ℝ))
  have hC_nonneg : 0 ≤ C := Finset.prod_nonneg (fun p _ => by positivity)
  refine ⟨C, hC_nonneg, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hmul := sigma_div_le_prod_primeFactors hk0
  rw [← Finset.prod_filter_mul_prod_filter_not k.primeFactors (· ≤ P)] at hmul
  have hsmall : ∏ p ∈ k.primeFactors.filter (· ≤ P), (1 + 2 / (p : ℝ)) ≤ C := by
    refine prod_le_prod_of_subset_of_one_le ?_ (fun p _ => by positivity) (fun p _ => ?_)
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact Finset.mem_range.mpr (by omega)
    · have : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
      linarith
  have hlarge : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ P), (1 + 2 / (p : ℝ)) ≤
      (k : ℝ) ^ δ := by
    have hstep1 : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ P), (1 + 2 / (p : ℝ)) ≤
        ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ P), (p : ℝ) ^ δ := by
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
      simp only [Finset.mem_filter] at hp
      have hpP : P < p := by omega
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hlog_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        rw [Real.le_log_iff_exp_le hp_pos]
        have he := Real.exp_one_lt_d9
        linarith
      have h2divP : 2 / (P : ℝ) ≤ δ := by
        rw [div_le_iff₀ hP_pos]
        have h1 : 2 ≤ (P : ℝ) * δ := (div_le_iff₀ hδ).mp hP_ge
        linarith
      have h2divp : 2 / (p : ℝ) ≤ δ * Real.log (p : ℝ) := by
        have hp_ge_P : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : P ≤ p)
        have h1 : 2 / (p : ℝ) ≤ 2 / (P : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hP_pos hp_ge_P
        have h2 : δ ≤ δ * Real.log (p : ℝ) := by nlinarith
        linarith
      calc
        1 + 2 / (p : ℝ) = 2 / (p : ℝ) + 1 := by ring
        _ ≤ Real.exp (2 / (p : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (δ * Real.log (p : ℝ)) := Real.exp_le_exp.mpr h2divp
        _ = (p : ℝ) ^ δ := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
    have hstep2 : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ P), (p : ℝ) ^ δ ≤
        ∏ p ∈ k.primeFactors, (p : ℝ) ^ δ := by
      refine prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        (fun p _ => by positivity) (fun p hp => ?_)
      have hp_mem : p ∈ k.primeFactors := (Finset.mem_sdiff.mp hp).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).one_le
      exact Real.one_le_rpow hp1 hδ.le
    have hstep3 : ∏ p ∈ k.primeFactors, (p : ℝ) ^ δ =
        (∏ p ∈ k.primeFactors, (p : ℝ)) ^ δ := by
      rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    have hrad_le : (∏ p ∈ k.primeFactors, (p : ℝ)) ≤ (k : ℝ) := by
      have hdvd : (∏ p ∈ k.primeFactors, p) ∣ k := by
        have hk_prod : ∏ p ∈ k.primeFactors, p ^ (k.factorization p) = k := by
          have h := Nat.prod_factorization_pow_eq_self hk0
          rwa [Finsupp.prod, Nat.support_factorization] at h
        conv_rhs => rw [← hk_prod]
        refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
        have hpos : k.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hp
        exact dvd_pow_self p hpos
      have hle_nat : ∏ p ∈ k.primeFactors, p ≤ k := Nat.le_of_dvd (by omega) hdvd
      simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr hle_nat)
    have hstep4 : (∏ p ∈ k.primeFactors, (p : ℝ)) ^ δ ≤ (k : ℝ) ^ δ :=
      Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hrad_le hδ.le
    exact le_trans hstep1 (le_trans hstep2 (by rw [hstep3]; exact hstep4))
  exact le_trans hmul (mul_le_mul hsmall hlarge
    (Finset.prod_nonneg (fun p _ => by positivity)) hC_nonneg)

/-- For every `ε > 0`, `k ↦ σ₁(k) / k^(1+ε)` attains a global maximum on `{k | 1 < k}`. -/
private lemma exists_maximizer {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 < n ∧
      ∀ k : ℕ, 1 < k →
        (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε) := by
  let f : ℕ → ℝ := fun k => (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε)
  have hf2_pos : 0 < f 2 := by
    have hsig2 : σ 1 2 = 3 := by decide
    simp only [f, hsig2]
    positivity
  obtain ⟨C, hC_nonneg, hC⟩ := exists_bound_sigma_div_le_mul_rpow (half_pos hε)
  let M : ℝ := max 1 (C / f 2)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_nonneg : 0 ≤ M := by linarith
  let K : ℕ := max 2 ⌈M ^ (2 / ε)⌉₊
  have hK2 : 2 ≤ K := le_max_left _ _
  have htail : ∀ k : ℕ, K < k → f k ≤ f 2 := by
    intro k hkK
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow_split : (k : ℝ) ^ (1 + ε) = (k : ℝ) * ((k : ℝ) ^ (ε / 2) * (k : ℝ) ^ (ε / 2)) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, ← Real.rpow_add hk_pos, add_halves]
    have hbound : f k ≤ C / (k : ℝ) ^ (ε / 2) := by
      have h1 := hC k hk1
      have hkhalf_pos : (0 : ℝ) < (k : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hk_pos _
      simp only [f]
      rw [hpow_split, div_le_div_iff₀ (by positivity) hkhalf_pos]
      have h1' : (σ 1 k : ℝ) ≤ C * (k : ℝ) ^ (ε / 2) * (k : ℝ) := (div_le_iff₀ hk_pos).mp h1
      nlinarith
    have hk_ge_Mpow : M ^ (2 / ε) ≤ (k : ℝ) := by
      have h1 : M ^ (2 / ε) ≤ (⌈M ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈M ^ (2 / ε)⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
      have h3 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK.le
      linarith
    have hkhalf_ge_M : M ≤ (k : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg _) hk_ge_Mpow (half_pos hε).le
      rw [← Real.rpow_mul hM_nonneg] at h1
      have hexp : 2 / ε * (ε / 2) = 1 := by field_simp
      rw [hexp, Real.rpow_one] at h1
      exact h1
    have hC_le : C / (k : ℝ) ^ (ε / 2) ≤ f 2 := by
      have hM_ge : C / f 2 ≤ M := le_max_right _ _
      have hkhalf_pos : (0 : ℝ) < (k : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hk_pos _
      rw [div_le_iff₀ hkhalf_pos]
      have hCf2 : C ≤ M * f 2 := (div_le_iff₀ hf2_pos).mp hM_ge
      nlinarith
    exact le_trans hbound hC_le
  have hne : (Finset.Icc 2 K).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hK2⟩⟩
  obtain ⟨n, hn_mem, hn_max⟩ := Finset.exists_max_image (Finset.Icc 2 K) f hne
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_mem).1
  refine ⟨n, by omega, fun k hk => ?_⟩
  by_cases hkK : k ≤ K
  · exact hn_max k (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
  · exact le_trans (htail k (by omega)) (hn_max 2 (Finset.mem_Icc.mpr ⟨le_rfl, hK2⟩))

/-- Lower bound for harmonic partial sums at powers of 2: `1 + t / 2 ≤ ∑_{j=0}^{2^t - 1} 1/(j+1)`. -/
private lemma harmonic_pow_two_ge (t : ℕ) :
    1 + (t : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ t), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : ∑ j ∈ Finset.range (2 ^ (t + 1)), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range (2 ^ t), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
        (∑ j ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))]
    have hblock : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)),
          (1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        intro j hj
        have hjlt : j < 2 ^ (t + 1) := (Finset.mem_Ico.mp hj).2
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (by omega : j + 1 ≤ 2 ^ (t + 1))
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (t + 1) - 2 ^ t = 2 ^ t := by
        rw [pow_succ]
        omega
      rw [hcard] at hsum
      have heq : ((2 ^ t : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast [pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
        field_simp
      linarith
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    linarith

/-- For any `m ≥ 1`, `σ₁(m!) / m! ≥ ∑_{j=0}^{m-1} 1 / (j + 1)`. -/
private lemma harmonic_le_sigma_factorial_div (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      (σ 1 (m.factorial) : ℝ) / (m.factorial : ℝ) := by
  set N : ℕ := m.factorial
  have hN_pos : 0 < N := Nat.factorial_pos m
  have hN_ne : N ≠ 0 := Nat.ne_of_gt hN_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  let g : ℕ → ℕ := fun j => N / (j + 1)
  have hsub : (Finset.range m).image g ⊆ N.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hdvd : (j + 1) ∣ N := Nat.dvd_factorial (by omega) (by omega)
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hN_ne⟩
  have hinj : Set.InjOn g (Finset.range m : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hdvd₁ : (j₁ + 1) ∣ N := Nat.dvd_factorial (by omega) (by omega)
    have hdvd₂ : (j₂ + 1) ∣ N := Nat.dvd_factorial (by omega) (by omega)
    have hmul₁ : g j₁ * (j₁ + 1) = N := Nat.div_mul_cancel hdvd₁
    have hmul₂ : g j₂ * (j₂ + 1) = N := Nat.div_mul_cancel hdvd₂
    have hg_pos : 0 < g j₁ := by
      by_contra h0
      have hg0 : g j₁ = 0 := by omega
      rw [hg0, zero_mul] at hmul₁
      omega
    have hcancel : g j₁ * (j₁ + 1) = g j₁ * (j₂ + 1) := by
      rw [hmul₁, ← hmul₂, heq]
    have hsucc : j₁ + 1 = j₂ + 1 := Nat.eq_of_mul_eq_mul_left hg_pos hcancel
    omega
  have hsum_nat : ∑ j ∈ Finset.range m, g j ≤ σ 1 N := by
    calc
      ∑ j ∈ Finset.range m, g j = ∑ d ∈ (Finset.range m).image g, d := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ d ∈ N.divisors, d := Finset.sum_le_sum_of_subset hsub
      _ = σ 1 N := by simp [ArithmeticFunction.sigma_apply]
  have hsum_real : ∑ j ∈ Finset.range m, ((g j : ℕ) : ℝ) ≤ (σ 1 N : ℝ) := by
    exact_mod_cast hsum_nat
  have hrew : ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
      (∑ j ∈ Finset.range m, ((g j : ℕ) : ℝ)) / (N : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hdvd : (j + 1) ∣ N := Nat.dvd_factorial (by omega) (by omega)
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((g j : ℕ) : ℝ) = (N : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      exact Nat.cast_div hdvd (by positivity)
    rw [hcast]
    field_simp
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum_real hN_posR.le

/-- There exist infinitely many colossally abundant numbers. -/
public theorem infinite_colossallyAbundant_proof :
    {n : ℕ | IsColossallyAbundant n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun M => ?_)
  let B : ℝ := (∑ k ∈ Finset.Icc 2 M, ((σ 1 k : ℝ) / (k : ℝ))) + 1
  have hB_pos : 0 < B := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 2 M, ((σ 1 k : ℝ) / (k : ℝ)) :=
      Finset.sum_nonneg (fun k _ => by positivity)
    linarith
  have hB_gt : ∀ k ∈ Finset.Icc 2 M, (σ 1 k : ℝ) / (k : ℝ) < B := by
    intro k hk
    have hle : (σ 1 k : ℝ) / (k : ℝ) ≤
        ∑ j ∈ Finset.Icc 2 M, ((σ 1 j : ℝ) / (j : ℝ)) :=
      Finset.single_le_sum (f := fun j => (σ 1 j : ℝ) / (j : ℝ)) (fun j _ => by positivity) hk
    linarith
  let t : ℕ := max 1 (2 * ⌈B⌉₊)
  let m : ℕ := 2 ^ t
  have hm2 : 2 ≤ m := by
    have ht1 : 1 ≤ t := le_max_left _ _
    have h2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht1
    simpa [m] using h2
  set N : ℕ := m.factorial
  have hN_gt_one : 1 < N := by
    have h1 : 2 = Nat.factorial 2 := by decide
    have h2 : Nat.factorial 2 ≤ m.factorial := Nat.factorial_le hm2
    omega
  have hN_gt_oneR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_one
  have hN_posR : (0 : ℝ) < (N : ℝ) := by linarith
  have hB_lt_N : B < (σ 1 N : ℝ) / (N : ℝ) := by
    have ht_ge : (2 : ℝ) * B ≤ (t : ℝ) := by
      have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      have h2 : 2 * ⌈B⌉₊ ≤ t := le_max_right 1 _
      have h2R : (2 : ℝ) * (⌈B⌉₊ : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2
      linarith
    have hharm := harmonic_pow_two_ge t
    have hfac := harmonic_le_sigma_factorial_div m
    linarith
  let r : ℝ := ((σ 1 N : ℝ) / (N : ℝ)) / B
  have hr_gt_one : 1 < r := (one_lt_div hB_pos).mpr hB_lt_N
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt_one
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_oneR
  let ε : ℝ := Real.log r / (2 * Real.log (N : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hB_lt_fN : B < (σ 1 N : ℝ) / (N : ℝ) ^ (1 + ε) := by
    have hNpow_lt_r : (N : ℝ) ^ ε < r := by
      rw [Real.rpow_def_of_pos hN_posR]
      have hexp : Real.log (N : ℝ) * ε = Real.log r / 2 := by
        simp only [ε]
        field_simp
      rw [hexp]
      calc
        Real.exp (Real.log r / 2) < Real.exp (Real.log r) :=
          Real.exp_lt_exp.mpr (by linarith)
        _ = r := Real.exp_log (by linarith)
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_posR ε
    have h1 : B * (N : ℝ) ^ ε < (σ 1 N : ℝ) / (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hNpow_lt_r hB_pos
      have hrB : B * r = (σ 1 N : ℝ) / (N : ℝ) := by
        simp only [r]
        field_simp
      linarith
    have hsplit : (N : ℝ) ^ (1 + ε) = (N : ℝ) * (N : ℝ) ^ ε := by
      rw [Real.rpow_add hN_posR, Real.rpow_one]
    rw [hsplit, lt_div_iff₀ (by positivity)]
    have h2 := (lt_div_iff₀ hN_posR).mp h1
    linarith
  obtain ⟨n, hn_gt_one, hn_max⟩ := exists_maximizer hε_pos
  have hn_ca : IsColossallyAbundant n := ⟨hn_gt_one, ε, hε_pos, hn_max⟩
  refine ⟨n, hn_ca, ?_⟩
  by_contra hle
  push Not at hle
  have hn_mem : n ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_oneR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfn_le_div : (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) := by
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      calc
        (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn_ge_oneR (by linarith)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_posR hpow_ge
  have hlt1 : (σ 1 n : ℝ) / (n : ℝ) < B := hB_gt n hn_mem
  have hle2 : (σ 1 N : ℝ) / (N : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε) :=
    hn_max N hN_gt_one
  linarith

end ColossalAbundantProof
