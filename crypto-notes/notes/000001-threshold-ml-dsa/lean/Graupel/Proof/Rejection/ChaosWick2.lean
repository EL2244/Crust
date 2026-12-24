import Graupel.Proof.Rejection.ChaosWick1
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Wick

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dv_eq (u : ι → ℝ) (p : MP ι) : dv u p = ∑ i, u i • pderiv i p := by
  simp [dv, LinearMap.sum_apply]

lemma lin_C (A : Matrix ι ι ℝ) (a : ℝ) : lin A (C a) = C a := by
  simp [lin]

lemma lin_X (A : Matrix ι ι ℝ) (i : ι) : lin A (X i) = ∑ j, C (A i j) * X j := by
  simp [lin]

lemma transl_C (v : ι → ℝ) (a : ℝ) : transl v (C a) = C a := by
  simp [transl]

lemma transl_X (v : ι → ℝ) (i : ι) : transl v (X i) = X i + C (v i) := by
  simp [transl]

lemma mulVec_row (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) (i : ι) :
    (O *ᵥ fun j => O i j) = Pi.single i 1 := by
  funext k
  have h := congrFun (congrFun hO k) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [mulVec, dotProduct, Pi.single_apply, h]

theorem wick_lin (hA : Alg ι) (O : Matrix ι ι ℝ) (hO : O * Oᵀ = 1) :
    ∀ (p : MP ι) (x : ι → ℝ), wick (lin O p) x = wick p (O *ᵥ x) := by
  refine induction_X_pderiv (fun p => ∀ x, wick (lin O p) x = wick p (O *ᵥ x)) ?_ ?_ ?_ ?_
  · intro x
    simp [wick_zero]
  · intro p q hp hq x
    rw [map_add, wick_add, wick_add, hp, hq]
  · intro a x
    rw [lin_C, wick_C, wick_C]
  · intro i q hq hd x
    have hdv : lin O (pderiv i q) = ∑ j, O i j • pderiv j (lin O q) := by
      rw [← dv_eq, hA.dv_lin, mulVec_row O hO i, hA.dv_single]
    have e1 : ∀ j, wick (C (O i j) * X j * lin O q) x =
        O i j * (x j * wick (lin O q) x - wick (pderiv j (lin O q)) x) := by
      intro j
      rw [mul_assoc, C_mul', wick_smul, wick_X_mul]
    rw [map_mul, lin_X, sum_mul, wick_sum]
    simp_rw [e1]
    rw [wick_X_mul, ← hq x, ← hd x, hdv, wick_sum]
    simp_rw [wick_smul]
    simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => by ring

lemma pderiv_transl (v : ι → ℝ) (i : ι) (q : MP ι) :
    pderiv i (transl v q) = transl v (pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [transl_C, pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul, transl_X, map_add,
      pderiv_C, add_zero]
    by_cases hij : j = i
    · subst hij
      rw [pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne hij, map_zero]

theorem wick_transl (v : ι → ℝ) :
    ∀ (p : MP ι) (x : ι → ℝ), wick (transl v p) x = wick p (x + v) := by
  refine induction_X_pderiv (fun p => ∀ x, wick (transl v p) x = wick p (x + v)) ?_ ?_ ?_ ?_
  · intro x
    simp [wick_zero]
  · intro p q hp hq x
    rw [map_add, wick_add, wick_add, hp, hq]
  · intro a x
    rw [transl_C, wick_C, wick_C]
  · intro i q hq hd x
    rw [map_mul, transl_X, add_mul, wick_add, wick_X_mul, C_mul', wick_smul, pderiv_transl, hq, hd,
      wick_X_mul, Pi.add_apply]
    ring

lemma wv_equiv (x : ι → ℝ) (m : ι → ℕ) :
    wv x (Finsupp.equivFunOnFinite.symm m) = ∏ i, He' (m i) (x i) := by
  simp [wv]

theorem wick_cp (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : wick (cp S K a) = chaos S K a := by
  funext x
  unfold cp chaos
  rw [wick_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [wick_monomial, wv_equiv]
  unfold Hm h'
  rw [prod_div_distrib, ← Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _]
  ring

lemma sgn_mul_self (ε : ι → Bool) (a : ι) : sign ε a * sign ε a = 1 := by
  unfold sign
  split_ifs <;> norm_num

lemma dg_mul_transpose (ε : ι → Bool) : dg ε * (dg ε)ᵀ = 1 := by
  unfold dg
  rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  exact sgn_mul_self ε a

lemma flip_eq_mulVec (ε : ι → Bool) (y : ι → ℝ) : Graupel.Rejection.Abstract.flip ε y = dg ε *ᵥ y := by
  funext a
  simp [Graupel.Rejection.Abstract.flip, dg, mulVec_diagonal]

lemma orth_UtD (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (ε : ι → Bool) :
    (Uᵀ * dg ε) * (Uᵀ * dg ε)ᵀ = 1 := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (dg ε),
    dg_mul_transpose, Matrix.one_mul, hU]

theorem wick_pi_rot (hA : Alg ι) (U : Matrix ι ι ℝ) (p : MP ι) (hU : Uᵀ * U = 1) :
    Pi (rot U (wick p)) = wick (piP (lin Uᵀ p)) := by
  funext y
  unfold Pi rot Graupel.Rejection.Abstract.average piP
  rw [wick_smul, wick_sum, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  dsimp only
  rw [hA.lin_lin, wick_lin hA _ (orth_UtD U hU ε), ← mulVec_mulVec, flip_eq_mulVec]

end Mldsa.LawG.Wick
