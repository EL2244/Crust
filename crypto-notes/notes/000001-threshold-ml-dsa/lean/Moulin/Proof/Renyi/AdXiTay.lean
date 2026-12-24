import Moulin.Proof.Renyi.AdXiPoly
import Moulin.Proof.Renyi.AsmChiPoly

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma hasSum_cosh_alt (x : ℝ) : HasSum (fun j => (1 + (-1) ^ j) / 2 * (x ^ j / (j ! : ℝ))) (Real.cosh x) := by
  have h1 : HasSum (fun j => x ^ j / (j ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun j => (-x) ^ j / (j ! : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have e : (fun j : ℕ => (1 + (-1 : ℝ) ^ j) / 2 * (x ^ j / (j ! : ℝ))) =
      fun i => (x ^ i / (i ! : ℝ) + (-x) ^ i / (i ! : ℝ)) / 2 := by
    funext j; rw [neg_pow x j]; ring
  rw [e, Real.cosh_eq]
  exact (h1.add h2).div_const 2

lemma hasSum_sinh_alt (x : ℝ) : HasSum (fun j => (1 - (-1) ^ j) / 2 * (x ^ j / (j ! : ℝ))) (Real.sinh x) := by
  have h1 : HasSum (fun j => x ^ j / (j ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun j => (-x) ^ j / (j ! : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have e : (fun j : ℕ => (1 - (-1 : ℝ) ^ j) / 2 * (x ^ j / (j ! : ℝ))) =
      fun i => (x ^ i / (i ! : ℝ) - (-x) ^ i / (i ! : ℝ)) / 2 := by
    funext j; rw [neg_pow x j]; ring
  rw [e, Real.sinh_eq]
  exact (h1.sub h2).div_const 2

lemma pm_nonneg (j : ℕ) : (0 : ℝ) ≤ (1 + (-1) ^ j) / 2 ∧ (0 : ℝ) ≤ (1 - (-1) ^ j) / 2 := by
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num

lemma odd_part_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ j ∈ range n, (1 - (-1) ^ (j + 1)) / 2 * (x ^ (j + 1) / ((j + 1)! : ℝ)) ≤ Real.sinh x := by
  have h := sum_le_hasSum (range (n + 1)) (fun j _ => mul_nonneg (pm_nonneg j).2 (by positivity))
    (hasSum_sinh_alt x)
  rw [sum_range_succ'] at h
  simpa using h

lemma odd_part_le' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ j ∈ range n, (1 - (-1) ^ (j + 1)) / 2 * (x ^ (j + 1) / ((j + 1)! : ℝ)) ≤ x * Real.cosh x := by
  have h := sum_le_hasSum (range n) (fun j _ => mul_nonneg (pm_nonneg j).1 (by positivity))
    (hasSum_cosh_alt x)
  calc _ ≤ ∑ j ∈ range n, x * ((1 + (-1) ^ j) / 2 * (x ^ j / (j ! : ℝ))) :=
        Finset.sum_le_sum fun j _ => ?_
    _ = x * ∑ j ∈ range n, (1 + (-1) ^ j) / 2 * (x ^ j / (j ! : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ x * Real.cosh x := mul_le_mul_of_nonneg_left h hx
  have e : (1 - (-1 : ℝ) ^ (j + 1)) / 2 = (1 + (-1) ^ j) / 2 := by rw [pow_succ]; ring
  rw [e, pow_succ]
  have hf : (j ! : ℝ) ≤ ((j + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  have hj : (0 : ℝ) < j ! := by positivity
  have hc := (pm_nonneg j).1
  have hxj : 0 ≤ x ^ j := pow_nonneg hx j
  have : x ^ j * x / ((j + 1)! : ℝ) ≤ x * (x ^ j / (j ! : ℝ)) := by
    rw [mul_div_assoc', mul_comm x (x ^ j)]
    exact div_le_div_of_nonneg_left (mul_nonneg hxj hx) hj hf
  calc (1 + (-1) ^ j) / 2 * (x ^ j * x / ((j + 1)! : ℝ)) ≤ (1 + (-1) ^ j) / 2 * (x * (x ^ j / (j ! : ℝ))) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

lemma cosh_sub_one_le (x : ℝ) : Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.cosh x := by
  have hs := Real.hasSum_cosh x
  have h1 := (hasSum_nat_add_iff' 1).2 hs
  simp only [range_one, sum_singleton, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h1
  have h2 := hs.mul_left (x ^ 2 / 2)
  refine hasSum_le (fun n => ?_) h1 h2
  have hf : (2 : ℝ) * ((2 * n)! : ℝ) ≤ ((2 * (n + 1))! : ℝ) := by
    have : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hF : (0 : ℝ) ≤ (2 * n)! := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ (4 * n ^ 2 + 6 * n) * (2 * n)! := mul_nonneg (by positivity) hF
    nlinarith
  have hp : x ^ (2 * (n + 1)) = x ^ 2 * x ^ (2 * n) := by ring
  rw [hp]
  have hx : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
  have h0 : (0 : ℝ) < (2 * n)! := by positivity
  have h0' : (0 : ℝ) < ((2 * (n + 1))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ h0']
  have hA : 0 ≤ x ^ 2 / 2 * (x ^ (2 * n) / ((2 * n)! : ℝ)) :=
    mul_nonneg (div_nonneg (sq_nonneg x) two_pos.le) (div_nonneg hx h0.le)
  calc x ^ 2 * x ^ (2 * n) = x ^ 2 / 2 * (x ^ (2 * n) / ((2 * n)! : ℝ)) * (2 * ((2 * n)! : ℝ)) := by
        field_simp
    _ ≤ x ^ 2 / 2 * (x ^ (2 * n) / ((2 * n)! : ℝ)) * ((2 * (n + 1))! : ℝ) :=
        mul_le_mul_of_nonneg_left hf hA

noncomputable def od (v : ι → ℝ) (q : MP ι) : MP ι := (1 / 2 : ℝ) • (transl v q - transl (-v) q)

lemma transl_split (v : ι → ℝ) (q : MP ι) : transl v q = q + Chi.sd v q + od v q := by
  unfold Chi.sd od; module

lemma od_eq (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    od v q = ∑ j ∈ range k, ((1 - (-1) ^ (j + 1)) / 2 * ((j + 1)! : ℝ)⁻¹) • dvn v (j + 1) q := by
  unfold od
  rw [taylor hq, taylor hq, tay, tay, sum_range_succ', sum_range_succ']
  simp only [dvn_neg, dvn_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    smul_smul]
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_smul, smul_smul]; congr 1; ring

lemma sd_eq (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    Chi.sd v q = ∑ j ∈ range k, ((1 + (-1) ^ (j + 1)) / 2 * ((j + 1)! : ℝ)⁻¹) • dvn v (j + 1) q := by
  rw [Chi.sd, taylor hq, taylor hq, tay, tay, sum_range_succ', sum_range_succ']
  simp only [dvn_neg, dvn_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    smul_add, smul_sum, smul_smul]
  have : q = (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • q := by rw [← add_smul]; norm_num
  have s : ∀ a b : MP ι, a + (1 / 2 : ℝ) • q + (b + (1 / 2 : ℝ) • q) - q = a + b := by
    intro a b; nth_rewrite 3 [this]; abel
  rw [s, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_smul]; congr 1; ring

variable {I : Finset ι}

lemma evI_sd (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0)
    (he : EvI I q) : EvI I (Chi.sd v q) := by
  rw [sd_eq A hq]
  refine EvI.sum _ _ fun j _ => ?_
  rcases Nat.even_or_odd (j + 1) with h | h
  · exact ((he.dvn hv (j + 1)).1 h).smul _
  · rw [h.neg_one_pow]; simp only [add_neg_cancel, zero_div, zero_mul, zero_smul]; exact EvI.zero

lemma odI_od (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0)
    (he : EvI I q) : OdI I (od v q) := by
  rw [od_eq A hq]
  refine OdI.sum _ _ fun j _ => ?_
  rcases Nat.even_or_odd (j + 1) with h | h
  · rw [h.neg_one_pow]; simp only [sub_self, zero_div, zero_mul, zero_smul]; exact OdI.zero
  · exact ((he.dvn hv (j + 1)).2 h).smul _

lemma nn_sd_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    nn (Chi.sd v q) ≤ √(sqn v * k) / 2 * Real.cosh √(sqn v * k) * nn (dv v q) := by
  set x := √(sqn v * k) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  rcases hx0.eq_or_lt with h0 | h0
  · have := Chi.sd_le A hq v (nn_nonneg q) (nn_dv A hq v)
    rw [← hx, ← h0, Real.cosh_zero, sub_self, zero_mul] at this
    exact this.trans (mul_nonneg (mul_nonneg (div_nonneg hx0 two_pos.le) (Real.cosh_pos _).le)
      (nn_nonneg _))
  · have h1 : nn (dv v q) ≤ x * (nn (dv v q) / x) := by rw [mul_div_cancel₀ _ h0.ne']
    have := Chi.sd_le A hq v (div_nonneg (nn_nonneg _) hx0) h1
    refine this.trans ?_
    have hc := cosh_sub_one_le x
    have : (Real.cosh x - 1) / x ≤ x / 2 * Real.cosh x := by
      rw [div_le_iff₀ h0]; nlinarith
    calc (Real.cosh x - 1) * (nn (dv v q) / x) = (Real.cosh x - 1) / x * nn (dv v q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (nn_nonneg _)

lemma nn_od_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    nn (od v q) ≤ Real.cosh √(sqn v * k) * nn (dv v q) := by
  set x := √(sqn v * k) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  rw [od_eq A hq]
  rcases hx0.eq_or_lt with h0 | h0
  · have := Chi.tail_le A hq v (nn_dv A hq v) (fun j => (1 - (-1) ^ j) / 2) fun j => (pm_nonneg j).2
    rw [← hx, ← h0] at this
    simp only [zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, sum_const_zero, zero_mul] at this
    exact this.trans (mul_nonneg (Real.cosh_pos _).le (nn_nonneg _))
  · have h1 : nn (dv v q) ≤ x * (nn (dv v q) / x) := by rw [mul_div_cancel₀ _ h0.ne']
    have := Chi.tail_le A hq v h1 (fun j => (1 - (-1) ^ j) / 2) fun j => (pm_nonneg j).2
    refine this.trans ?_
    have hs := odd_part_le' hx0 k
    calc (∑ j ∈ range k, (1 - (-1) ^ (j + 1)) / 2 * (x ^ (j + 1) / ((j + 1)! : ℝ))) *
          (nn (dv v q) / x) ≤ x * Real.cosh x * (nn (dv v q) / x) :=
          mul_le_mul_of_nonneg_right hs (div_nonneg (nn_nonneg _) hx0)
      _ = _ := by field_simp

lemma nn_even_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    nn (q + Chi.sd v q) ≤ Real.cosh √(sqn v * k) * nn q := by
  have := Chi.sd_le A hq v (nn_nonneg q) (nn_dv A hq v)
  refine (nn_add A _ _).trans ?_
  linarith

lemma nn_od_le' (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) (v : ι → ℝ) :
    nn (od v q) ≤ Real.sinh √(sqn v * k) * nn q := by
  rw [od_eq A hq]
  have := Chi.tail_le A hq v (nn_dv A hq v) (fun j => (1 - (-1) ^ j) / 2) fun j => (pm_nonneg j).2
  refine this.trans (mul_le_mul_of_nonneg_right (odd_part_le (Real.sqrt_nonneg _) k) (nn_nonneg _))

lemma fis_add_par (A : Alg ι) {p q : MP ι} (hp : EvI I p) (hq : OdI I q) :
    fis (p + q) (p + q) = fis p p + fis q q := by
  rw [A.add_left, A.add_right, A.add_right, fis_evI_odI hp hq, A.symm q p, fis_evI_odI hp hq]; ring

theorem acc_le (A : Alg ι) {k : ℕ} {q q0 : MP ι} (hq : Dg k q) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) (he : EvI I q) (he0 : EvI I q0) :
    fis (transl v q - q0) (transl v q - q0) ≤
      (nn (q - q0) + √(sqn v * k) / 2 * Real.cosh √(sqn v * k) * nn (dv v q)) ^ 2 +
        (Real.cosh √(sqn v * k) * nn (dv v q)) ^ 2 := by
  have e : transl v q - q0 = (q - q0 + Chi.sd v q) + od v q := by rw [transl_split]; abel
  rw [e, fis_add_par A ((he.sub he0).add (evI_sd A hq hv he)) (odI_od A hq hv he), ← nn_sq A,
    ← nn_sq A]
  have h1 := (nn_add A (q - q0) (Chi.sd v q)).trans (add_le_add le_rfl (nn_sd_le A hq v))
  have h2 := nn_od_le A hq v
  have a1 := nn_nonneg (q - q0 + Chi.sd v q)
  have a2 := nn_nonneg (od v q)
  gcongr

theorem grow_le (A : Alg ι) {k : ℕ} {q : MP ι} (hq : Dg k q) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) (he : EvI I q) :
    fis (transl v q) (transl v q) ≤ (2 * Real.cosh √(sqn v * k) ^ 2 - 1) * fis q q := by
  have e : transl v q = (q + Chi.sd v q) + od v q := by rw [transl_split]
  rw [e, fis_add_par A (he.add (evI_sd A hq hv he)) (odI_od A hq hv he), ← nn_sq A, ← nn_sq A,
    ← nn_sq A]
  have h1 := nn_even_le A hq v
  have h2 := nn_od_le' A hq v
  have a1 := nn_nonneg (q + Chi.sd v q)
  have a2 := nn_nonneg (od v q)
  have hcs : Real.sinh √(sqn v * k) ^ 2 = Real.cosh √(sqn v * k) ^ 2 - 1 := by
    rw [Real.cosh_sq]; ring
  have b1 : nn (q + Chi.sd v q) ^ 2 ≤ (Real.cosh √(sqn v * k) * nn q) ^ 2 := by gcongr
  have b2 : nn (od v q) ^ 2 ≤ (Real.sinh √(sqn v * k) * nn q) ^ 2 := by
    have := Real.sinh_nonneg_iff.2 (Real.sqrt_nonneg (sqn v * k))
    gcongr
  nlinarith

theorem fis_dv_iso (A : Alg ι) {q : MP ι} (hq : AllEv I q)
    (hsym : ∀ a ∈ I, ∀ b ∈ I, lin (Grad.sw a b) q = q) {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0)
    {a : ι} (ha : a ∈ I) : fis (dv v q) (dv v q) = sqn v * fis (pderiv a q) (pderiv a q) := by
  have hdiag : ∀ b ∈ I, fis (pderiv b q) (pderiv b q) = fis (pderiv a q) (pderiv a q) := by
    intro b hb
    have h1 : pderiv b q = lin (Grad.sw b a) (pderiv a q) := by
      conv_lhs => rw [← A.dv_single, ← hsym b hb a ha, A.dv_lin, Grad.sw_single, A.dv_single]
    rw [h1, A.lin_adj, A.lin_lin, Grad.sw_orth, A.lin_one]
  have horth : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
      fis (v i • pderiv i q) (v i' • pderiv i' q) = 0 := by
    intro i hi i' hi' hne
    rw [A.smul_left, A.smul_right]
    suffices h : fis (pderiv i q) (pderiv i' q) = 0 by rw [h]; ring
    unfold fis
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 := hq _ (mem_support_pderiv hm) i hi
    have : (pderiv i' q).coeff m = 0 := by
      by_contra hc
      have hm2 := hq _ (mem_support_pderiv (mem_support_iff.2 hc)) i hi
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl, if_neg hne.symm,
        add_zero] at hm1 hm2
      exact (Nat.not_even_iff_odd.2 (Nat.odd_add_one.2 (Nat.not_odd_iff_even.2 hm2))) hm1
    rw [this, mul_zero]
  rw [dv_supp hv, A.pyth I _ horth]
  have e1 : sqn v = ∑ i ∈ I, v i ^ 2 := by
    unfold sqn
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hv i hi]; ring).symm
  rw [e1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [A.smul_left, A.smul_right, hdiag i hi]; ring

end Moulin.Proof.Renyi.Ad.XiP
