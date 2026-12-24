import Moulin.Proof.Renyi.ChaosSpec

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dv_apply (u : ι → ℝ) (p : MP ι) : dv u p = ∑ i, u i • pderiv i p := by
  simp [dv, LinearMap.sum_apply]

lemma dv_X_mul (v : ι → ℝ) (i : ι) (r : MP ι) : dv v (X i * r) = X i * dv v r + v i • r := by
  simp only [dv_apply, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj.symm, hj]
    · simp

lemma dv_neg (v : ι → ℝ) (p : MP ι) : dv (-v) p = - dv v p := by
  simp [dv_apply, Finset.sum_neg_distrib]

noncomputable def dvn (v : ι → ℝ) (j : ℕ) (p : MP ι) : MP ι := (dv v ^ j) p

lemma dvn_zero (v : ι → ℝ) (p : MP ι) : dvn v 0 p = p := by simp [dvn]
lemma dvn_succ (v : ι → ℝ) (j : ℕ) (p : MP ι) : dvn v (j + 1) p = dv v (dvn v j p) := by
  simp [dvn, pow_succ']
lemma dvn_succ' (v : ι → ℝ) (j : ℕ) (p : MP ι) : dvn v (j + 1) p = dvn v j (dv v p) := by
  simp [dvn, pow_succ]

lemma dvn_neg (v : ι → ℝ) (j : ℕ) (p : MP ι) : dvn (-v) j p = (-1 : ℝ) ^ j • dvn v j p := by
  induction j with
  | zero => simp [dvn_zero]
  | succ j ih => rw [dvn_succ, ih, dv_neg, dvn_succ, map_smul, pow_succ]; simp

lemma dvn_X_mul (v : ι → ℝ) (i : ι) (r : MP ι) (j : ℕ) :
    dvn v (j + 1) (X i * r) = X i * dvn v (j + 1) r + ((j + 1 : ℝ) * v i) • dvn v j r := by
  induction j with
  | zero => simp [dvn_succ, dvn_zero, dv_X_mul]
  | succ j ih =>
    rw [dvn_succ, ih, map_add, dv_X_mul, map_smul, ← dvn_succ, ← dvn_succ, add_assoc, ← add_smul]
    congr 2; push_cast; ring

noncomputable def tay (v : ι → ℝ) (n : ℕ) (p : MP ι) : MP ι :=
  ∑ j ∈ range n, ((j ! : ℝ)⁻¹) • dvn v j p

lemma tay_smul (v : ι → ℝ) (n : ℕ) (c : ℝ) (p : MP ι) : tay v n (c • p) = c • tay v n p := by
  simp only [tay, dvn, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
lemma tay_sum {α : Type} (s : Finset α) (f : α → MP ι) (v : ι → ℝ) (n : ℕ) :
    tay v n (∑ a ∈ s, f a) = ∑ a ∈ s, tay v n (f a) := by
  simp only [tay, dvn, map_sum, Finset.smul_sum]; exact Finset.sum_comm

lemma tay_X_mul (v : ι → ℝ) (i : ι) (r : MP ι) (n : ℕ) :
    tay v (n + 1) (X i * r) = X i * tay v (n + 1) r + v i • tay v n r := by
  simp only [tay, Finset.sum_range_succ', dvn_X_mul, dvn_zero, smul_add, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
  have : ∀ j : ℕ, (((j + 1)! : ℕ) : ℝ)⁻¹ * ((j + 1 : ℝ) * v i) = v i * ((j ! : ℕ) : ℝ)⁻¹ := by
    intro j
    have : (j ! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp
  simp only [this]; abel

theorem taylor_hom (v : ι → ℝ) : ∀ (k : ℕ) (p : MP ι), p.IsHomogeneous k → ∀ n, k < n →
    transl v p = tay v n p := by
  intro k
  induction k with
  | zero =>
    intro p hp n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hC : p = C (p.coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      by_cases h0 : p = 0
      · simp [h0]
      · exact hp.totalDegree h0
    rw [hC]
    have hz : ∀ j, dvn v (j + 1) (C (p.coeff 0) : MP ι) = 0 := fun j => by
      rw [dvn_succ', dv_apply]; simp [dvn]
    simp [tay, Finset.sum_range_succ', hz, dvn_zero, transl]
  | succ k ih =>
    intro p hp n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hE := hp.sum_X_mul_pderiv
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp' : p = (((k + 1 : ℕ) : ℝ)⁻¹) • ∑ i, X i * pderiv i p := by
      rw [hE, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [hp', map_smul, tay_smul, map_sum, tay_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : (pderiv i p).IsHomogeneous k := by simpa using hp.pderiv (i := i)
    rw [tay_X_mul, map_mul, ← ih _ hd (n + 1) (by omega), ← ih _ hd n (by omega)]
    simp [transl, add_mul, smul_eq_C_mul]

def Dg (k : ℕ) (p : MP ι) : Prop :=
  ∃ f : ℕ → MP ι, (∀ j, (f j).IsHomogeneous j) ∧ p = ∑ j ∈ range (k + 1), f j

lemma Dg.of_hom {k : ℕ} {p : MP ι} (hp : p.IsHomogeneous k) : Dg k p := by
  refine ⟨fun j => if j = k then p else 0, fun j => ?_, by simp⟩
  by_cases h : j = k
  · simp [h, hp]
  · simp [h, isHomogeneous_zero]

lemma Dg.dv (A : Alg ι) {k : ℕ} {p : MP ι} (v : ι → ℝ) (hp : Dg k p) : Dg k (Renyi.dv v p) := by
  obtain ⟨f, hf, rfl⟩ := hp
  refine ⟨fun j => if j < k then Renyi.dv v (f (j + 1)) else 0, fun j => ?_, ?_⟩
  · by_cases h : j < k
    · simpa [h] using A.dv_hom v (j + 1) _ (hf (j + 1))
    · simp [h, isHomogeneous_zero]
  · rw [map_sum, Finset.sum_range_succ', A.dv_hom_zero v _ (hf 0), add_zero, Finset.sum_range_succ]
    simp only [lt_irrefl, if_false, add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]

lemma Dg.dvn (A : Alg ι) {k : ℕ} {p : MP ι} (v : ι → ℝ) (hp : Dg k p) (j : ℕ) : Dg k (Renyi.dvn v j p) := by
  induction j with
  | zero => simpa [dvn_zero]
  | succ j ih => rw [dvn_succ]; exact ih.dv A v

theorem taylor {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) : transl v p = tay v (k + 1) p := by
  obtain ⟨f, hf, rfl⟩ := hp
  rw [map_sum, tay_sum]
  exact Finset.sum_congr rfl fun j hj => taylor_hom v j _ (hf j) _ (Finset.mem_range.mp hj)

lemma Alg.sum_right (A : Alg ι) {α : Type} (s : Finset α) (p : MP ι) (f : α → MP ι) :
    fis p (∑ a ∈ s, f a) = ∑ a ∈ s, fis p (f a) := by
  rw [A.symm, A.sum_left]; exact Finset.sum_congr rfl fun a _ => A.symm _ _

lemma Alg.smul_right (A : Alg ι) (c : ℝ) (p q : MP ι) : fis p (c • q) = c * fis p q := by
  rw [A.symm, A.smul_left, A.symm]

lemma Alg.add_right (A : Alg ι) (p q q' : MP ι) : fis p (q + q') = fis p q + fis p q' := by
  rw [A.symm, A.add_left, A.symm q, A.symm q']

lemma Alg.pyth (A : Alg ι) {α : Type} [DecidableEq α] (s : Finset α) (f : α → MP ι)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → fis (f a) (f b) = 0) :
    fis (∑ a ∈ s, f a) (∑ a ∈ s, f a) = ∑ a ∈ s, fis (f a) (f a) := by
  rw [A.sum_left]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [A.sum_right, Finset.sum_eq_single a]
  · intro b hb hba; exact h a ha b hb hba.symm
  · intro h'; exact absurd ha h'

lemma on_univ (p : MP ι) : On univ p := fun _ _ i hi => absurd (mem_univ i) hi

lemma sqn_nonneg (v : ι → ℝ) : 0 ≤ sqn v := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma sqn_neg (v : ι → ℝ) : sqn (-v) = sqn v := by simp [sqn]

theorem dv_le_Dg (A : Alg ι) {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) :
    fis (dv v p) (dv v p) ≤ sqn v * k * fis p p := by
  obtain ⟨f, hf, rfl⟩ := hp
  rw [A.pyth _ f fun a _ b _ hab => A.orth_deg a b _ _ (hf a) (hf b) hab, map_sum, A.pyth,
    Finset.mul_sum]
  · refine Finset.sum_le_sum fun j hj => ?_
    have h1 := A.dv_le v univ j _ (on_univ _) (hf j)
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine h1.trans ?_
    have := sqn_nonneg v; have := A.nonneg (f j)
    unfold sqn at *; gcongr
  · intro a _ b _ hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [A.dv_hom_zero v _ (hf 0)]; simpa using A.smul_left 0 0 _
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [A.dv_hom_zero v _ (hf 0)]; simpa using A.smul_right 0 _ 0
    exact A.orth_deg _ _ _ _ (A.dv_hom v a _ (hf a)) (A.dv_hom v b _ (hf b)) (by omega)

noncomputable def nn (p : MP ι) : ℝ := √(fis p p)

lemma nn_nonneg (p : MP ι) : 0 ≤ nn p := Real.sqrt_nonneg _
lemma nn_sq (A : Alg ι) (p : MP ι) : nn p ^ 2 = fis p p := Real.sq_sqrt (A.nonneg p)

lemma nn_smul (A : Alg ι) (c : ℝ) (p : MP ι) : nn (c • p) = |c| * nn p := by
  unfold nn
  rw [A.smul_left, A.smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma nn_add (A : Alg ι) (p q : MP ι) : nn (p + q) ≤ nn p + nn q := by
  have hp := nn_nonneg p; have hq := nn_nonneg q
  have hcs : fis p q ≤ nn p * nn q := by
    have := A.cs p q
    rw [← nn_sq A p, ← nn_sq A q, ← mul_pow] at this
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq' this (by positivity) |> fun h => abs_le.mpr h)
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [A.add_left, A.add_right, A.add_right, A.symm q p, ← nn_sq A p, ← nn_sq A q]
  nlinarith

lemma nn_sum (A : Alg ι) {α : Type} (s : Finset α) (f : α → MP ι) :
    nn (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nn (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nn, fis]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [nn_add A (f a) (∑ a ∈ s, f a)]

lemma nn_dv (A : Alg ι) {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) :
    nn (dv v p) ≤ √(sqn v * k) * nn p := by
  unfold nn
  rw [← Real.sqrt_mul (mul_nonneg (sqn_nonneg v) (Nat.cast_nonneg k))]
  exact Real.sqrt_le_sqrt (dv_le_Dg A hp v)

lemma nn_dvn (A : Alg ι) {k : ℕ} {p : MP ι} (hp : Dg k p) (v : ι → ℝ) (j : ℕ) :
    nn (dvn v j p) ≤ √(sqn v * k) ^ j * nn p := by
  induction j with
  | zero => simp [dvn_zero]
  | succ j ih =>
    rw [dvn_succ]
    refine (nn_dv A (hp.dvn A v j) v).trans ?_
    rw [pow_succ', mul_assoc]; gcongr

end Moulin.Proof.Renyi
