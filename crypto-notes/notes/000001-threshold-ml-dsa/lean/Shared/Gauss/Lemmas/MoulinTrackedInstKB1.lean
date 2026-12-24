import Shared.Gauss.Lemmas.RimeCMRingGraupel

open Finset Matrix Polynomial
open scoped BigOperators

namespace Shared.Mldsa.MoulinTracked.Inst.KB
set_option maxRecDepth 8000
open Common.Smoothing (nega rmul toPoly coeff_toPoly toPoly_rmul rmul_comm)
open Shared.MldsaGraupel.Rime.C (Q conj corr_all)

theorem nega_transpose (a : Fin 256 → ℝ) : (nega a)ᵀ = nega (conj a) := by
  ext i j
  simp only [Matrix.transpose_apply, nega, conj]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : i ≤ j := h.le
    have h2 : ¬ j ≤ i := not_le.2 h
    have h3 : i - j ≠ 0 := sub_ne_zero.2 h.ne
    rw [if_pos h1, if_neg h2, if_neg h3, neg_sub, neg_neg]
  · simp
  · have h1 : ¬ i ≤ j := not_le.2 h
    have h2 : j ≤ i := h.le
    have h3 : i - j ≠ 0 := sub_ne_zero.2 h.ne'
    rw [if_neg h1, if_pos h2, if_neg h3, neg_sub]

section poly

lemma mk_rmul (a b : Fin 256 → ℝ) :
    AdjoinRoot.mk ((X ^ 256 + 1 : ℝ[X])) (toPoly (rmul a b)) = AdjoinRoot.mk ((X ^ 256 + 1 : ℝ[X])) (toPoly a) * AdjoinRoot.mk ((X ^ 256 + 1 : ℝ[X])) (toPoly b) := by
  rw [toPoly_rmul, ← map_mul]
  apply AdjoinRoot.mk_eq_mk.mpr
  have h := Polynomial.modByMonic_add_div (toPoly a * toPoly b) ((X ^ 256 + 1 : ℝ[X]))
  exact ⟨-((toPoly a * toPoly b) /ₘ ((X ^ 256 + 1 : ℝ[X]))), by linear_combination h⟩

lemma toPoly_inj {c c' : Fin 256 → ℝ} (h : AdjoinRoot.mk ((X ^ 256 + 1 : ℝ[X])) (toPoly c) = AdjoinRoot.mk ((X ^ 256 + 1 : ℝ[X])) (toPoly c')) :
    c = c' := by
  have hdvd := AdjoinRoot.mk_eq_mk.mp h
  have hd : (((X ^ 256 + 1 : ℝ[X]))).degree = 256 := by
    simpa using Polynomial.degree_X_pow_add_C (by norm_num : 0 < 256) (1 : ℝ)
  have hlt : (toPoly c - toPoly c').degree < (((X ^ 256 + 1 : ℝ[X]))).degree := by
    rw [hd]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_) <;>
      exact Polynomial.degree_sum_fin_lt _
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
  funext i
  have := congrArg (fun p : ℝ[X] => p.coeff i) h0
  simp only [Polynomial.coeff_sub, coeff_toPoly, Polynomial.coeff_zero] at this
  linarith

theorem rmul_assoc (a b x : Fin 256 → ℝ) : rmul a (rmul b x) = rmul (rmul a b) x := by
  apply toPoly_inj
  rw [mk_rmul, mk_rmul, mk_rmul, mk_rmul, mul_assoc]
end poly

theorem nega_mul (a b : Fin 256 → ℝ) : nega a * nega b = nega (rmul a b) := by
  have h : ∀ v, (nega a * nega b) *ᵥ v = nega (rmul a b) *ᵥ v := fun v => by
    rw [← Matrix.mulVec_mulVec]
    exact rmul_assoc a b v
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem normsq_Q (c x : Fin 256 → ℝ) : ∑ k, rmul c x k ^ 2 = Q (rmul (conj c) c) x := by
  simp only [Q]
  rw [← nega_mul, ← Matrix.mulVec_mulVec, ← nega_transpose, Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]
  simp [rmul, dotProduct, sq]

theorem normsq_corr (c x : Fin 256 → ℝ) :
    ∑ k, rmul c x k ^ 2 = ∑ m, rmul c (conj c) m * rmul x (conj x) m := by
  rw [normsq_Q, corr_all, rmul_comm (conj c) c]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def e1 (m : Fin 256) : Fin 256 → ℝ := Pi.single m 1

lemma Q_e1 (m : Fin 256) (x : Fin 256 → ℝ) : Q (e1 m) x = rmul x (conj x) m := by
  rw [corr_all]
  simp [e1, Pi.single_apply]

lemma Q_neg (g x : Fin 256 → ℝ) : Q (-g) x = -Q g x := by
  unfold Q
  have : nega (-g) = -nega g := by ext i j; simp only [nega, Pi.neg_apply, Matrix.neg_apply]; split_ifs <;> ring
  rw [this, Matrix.neg_mulVec, dotProduct_neg]

lemma Q_transpose (g x : Fin 256 → ℝ) : Q g x = Q (conj g) x := by
  simp only [Q]
  rw [← nega_transpose, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  exact dotProduct_comm _ _

lemma conj_e1 {m : Fin 256} (hm : m ≠ 0) : conj (e1 m) = -e1 (-m) := by
  funext k
  simp only [conj, e1, Pi.neg_apply, Pi.single_apply]
  by_cases hk : k = 0
  · subst hk
    have : (0 : Fin 256) ≠ -m := fun h => hm (by rw [← neg_neg m, ← h, neg_zero])
    simp [hm.symm, this]
  · rw [if_neg hk]
    by_cases h : -k = m
    · have : k = -m := by rw [← h, neg_neg]
      simp [this]
    · have : k ≠ -m := fun h' => h (by rw [h', neg_neg])
      simp [h, this]

theorem auto_neg (x : Fin 256 → ℝ) {m : Fin 256} (hm : m ≠ 0) :
    rmul x (conj x) (-m) = -rmul x (conj x) m := by
  rw [← Q_e1, ← Q_e1, Q_transpose (e1 m), conj_e1 hm, Q_neg, neg_neg]

end Shared.Mldsa.MoulinTracked.Inst.KB
