import Graupel.Proof.Rejection.ChaosTay
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mldsa.LawG.Grad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma piP_smul (c : ℝ) (p : MP ι) : piP (c • p) = c • piP p := by
  simp only [piP, map_smul, ← Finset.smul_sum]; exact smul_comm _ _ _

lemma piP_sum {α : Type} (s : Finset α) (f : α → MP ι) : piP (∑ a ∈ s, f a) = ∑ a ∈ s, piP (f a) := by
  simp only [piP, map_sum]; rw [Finset.sum_comm, Finset.smul_sum]

lemma sgn_xor (η ε : ι → Bool) (a : ι) : sign η a * sign ε a = sign (fun b => η b == ε b) a := by
  unfold sign; cases h1 : η a <;> cases h2 : ε a <;> simp [h1, h2]

lemma piP_dg (A : Alg ι) (η : ι → Bool) (p : MP ι) : piP (lin (dg η) p) = piP p := by
  unfold piP; congr 1
  let e : (ι → Bool) ≃ (ι → Bool) := Function.Involutive.toPerm (fun ε b => η b == ε b) fun ε => by
    funext b; cases η b <;> cases h : ε b <;> simp [h]
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  rw [A.lin_lin, dg, dg, diagonal_mul_diagonal]
  congr 3; funext a; exact sgn_xor η ε a

def sw (a b : ι) : Matrix ι ι ℝ := Matrix.of fun i j => if j = Equiv.swap a b i then 1 else 0

lemma sw_mul (a b : ι) (ε : ι → Bool) : dg ε * sw a b = sw a b * dg (ε ∘ Equiv.swap a b) := by
  ext i j
  simp only [dg, sw, diagonal_mul, mul_diagonal, of_apply]
  by_cases h : j = Equiv.swap a b i
  · subst h; simp [sign]
  · simp [h]

lemma sw_orth (a b : ι) : sw a b * (sw a b)ᵀ = (1 : Matrix ι ι ℝ) := by
  ext i j
  simp only [sw, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, if_true, one_apply, EmbeddingLike.apply_eq_iff_eq]

lemma sw_single (a b : ι) : sw a b *ᵥ Pi.single a (1 : ℝ) = Pi.single b 1 := by
  funext i
  simp only [mulVec_single_one, sw, col_apply, of_apply, Pi.single_apply]
  have : a = Equiv.swap a b i ↔ i = b := by
    rw [eq_comm, Equiv.swap_apply_eq_iff]; simp
  simp [this]

lemma lin_sw_piP (A : Alg ι) (a b : ι) (p : MP ι) : lin (sw a b) (piP p) = piP (lin (sw a b) p) := by
  unfold piP
  rw [map_smul, map_sum]
  refine congrArg (((2 : ℝ) ^ Fintype.card ι)⁻¹ • ·) ?_
  let e : (ι → Bool) ≃ (ι → Bool) := Function.Involutive.toPerm (fun ε => ε ∘ Equiv.swap a b) fun ε => by
    funext c; simp
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  rw [A.lin_lin, A.lin_lin, sw_mul]; rfl

noncomputable def ell (t : ℝ) : MP ι := ∑ a, C t * X a

lemma lin_X (M : Matrix ι ι ℝ) (i : ι) : lin M (X i) = ∑ j, C (M i j) * X j := by simp [lin]

lemma lin_sw_ell (a b : ι) (t : ℝ) : lin (sw a b) (ell t) = ell t := by
  unfold ell
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.swap a b) _ _ fun i => ?_
  rw [map_mul, lin_X, Finset.sum_eq_single (Equiv.swap a b i)]
  · simp [sw, lin]
  · intro j _ hj; simp [sw, hj]
  · simp

lemma row_eq {U : Matrix ι ι ℝ} (hU : Flat U) (i : ι) :
    lin Uᵀ (X i) = lin (dg fun a => decide (0 ≤ U a i)) (ell √(1 / (Fintype.card ι : ℝ))) := by
  unfold ell
  rw [lin_X, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, lin_X, Finset.sum_eq_single a]
  · have habs : √(1 / (Fintype.card ι : ℝ)) = |U a i| := by rw [← hU.flat a i, Real.sqrt_sq_eq_abs]
    have : lin (dg fun a => decide (0 ≤ U a i)) (C √(1 / (Fintype.card ι : ℝ)) : MP ι)
        = C √(1 / (Fintype.card ι : ℝ)) := by simp [lin]
    rw [this, ← mul_assoc, ← C_mul, habs]
    congr 2
    simp only [dg, diagonal_apply_eq, sign, transpose_apply]
    by_cases h : 0 ≤ U a i
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  · intro j _ hj; simp [dg, diagonal_apply_ne _ hj.symm]
  · simp

lemma cp_single (i : ι) (k : ℕ) (a : (ι → ℕ) → ℝ) : ∃ c : ℝ, cp {i} k a = c • (X i : MP ι) ^ k := by
  refine ⟨a (Pi.single i k) / √(∏ j, (((Pi.single i k : ι → ℕ) j)! : ℝ)), ?_⟩
  have : piAntidiag ({i} : Finset ι) k = {Pi.single i k} := by
    ext m
    simp only [mem_piAntidiag, sum_singleton, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; funext j
      by_cases hj : j = i
      · subst hj; simp [h1]
      · simp only [Pi.single_apply, hj, if_false]; by_contra h; exact hj (h2 j h)
    · rintro rfl; refine ⟨by simp, fun j hj => ?_⟩
      by_contra h; simp [Pi.single_apply, h] at hj
  rw [cp, this, sum_singleton, X_pow_eq_monomial, smul_monomial]
  congr 1
  · congr 1; ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  · simp

lemma FP_sym (A : Alg ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Flat U) (k : ℕ) (a b : ι) :
    lin (sw a b) (FP d U 1 k) = FP d U 1 k := by
  unfold FP
  rw [map_sum, piP_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hS).2
  obtain ⟨c, hc⟩ := cp_single i k (dS d {i})
  rw [hc, map_smul, map_pow, row_eq hU, ← map_pow, piP_smul, piP_dg A, map_smul, lin_sw_piP A, map_pow,
    lin_sw_ell]

lemma pderiv_orth (A : Alg ι) (p : MP ι) {a b : ι} (hab : a ≠ b) :
    fis (pderiv a (piP p)) (pderiv b (piP p)) = 0 := by
  unfold fis
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_pderiv, coeff_pderiv, A.coeff_piP, A.coeff_piP]
  by_cases h1 : ∀ i, Even ((m + Finsupp.single a 1 : ι →₀ ℕ) i)
  · have h2 : ¬ ∀ i, Even ((m + Finsupp.single b 1 : ι →₀ ℕ) i) := fun h2 => by
      have e1 := h1 a; have e2 := h2 a
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at e1
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hab, add_zero] at e2
      exact (Nat.even_add_one.mp e1) e2
    rw [if_neg h2]; ring
  · rw [if_neg h1]; ring

theorem grad_eq (A : Alg ι) (L : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Flat U) (k : ℕ)
    (v : ι → ℝ) : fis (dv v (FP d U 1 k)) (dv v (FP d U 1 k)) =
      sqn v * (k / Fintype.card ι) * fis (FP d U 1 k) (FP d U 1 k) := by
  set q := FP d U 1 k with hq
  have hdiag : ∀ a b, fis (pderiv a q) (pderiv a q) = fis (pderiv b q) (pderiv b q) := fun a b => by
    have h1 : pderiv a q = lin (sw a b) (pderiv b q) := by
      conv_lhs => rw [← A.dv_single, hq, ← FP_sym A d hU k a b, A.dv_lin, sw_single, A.dv_single]
    rw [h1, A.lin_adj, A.lin_lin, sw_orth, A.lin_one]
  have hE := A.euler k q q (L.FP_hom d U 1 k)
  have h1 : fis (dv v q) (dv v q) = ∑ a, v a ^ 2 * fis (pderiv a q) (pderiv a q) := by
    rw [dv_apply, A.pyth]
    · exact Finset.sum_congr rfl fun a _ => by rw [A.smul_left, A.smul_right]; ring
    · intro a _ b _ hab
      rw [A.smul_left, A.smul_right, hq, FP, pderiv_orth A _ hab]; simp
  rw [h1, sqn, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have : (k : ℝ) * fis q q = Fintype.card ι * fis (pderiv a q) (pderiv a q) := by
    rw [hE, Finset.sum_congr rfl fun b _ => hdiag b a]; simp
  rw [mul_assoc, div_mul_eq_mul_div, this]; field_simp

end Mldsa.LawG.Grad
