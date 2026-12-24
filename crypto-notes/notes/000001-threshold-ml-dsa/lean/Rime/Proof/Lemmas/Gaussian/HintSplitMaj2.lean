import Rime.Proof.Lemmas.Gaussian.HintDefs

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints.SplitMaj
open Rime.Lemmas.Hybrids (nsq rho Nd NdV)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def SigV (σ v : ι → ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => σ i ^ 2) - ((1 - ω ^ 2) / nsq σ v) • Matrix.vecMulVec v v

noncomputable def SigVi (σ v : ι → ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => 1 / σ i ^ 2) +
    ((1 / ω ^ 2 - 1) / nsq σ v) • Matrix.vecMulVec (fun i => v i / σ i ^ 2) (fun i => v i / σ i ^ 2)

omit [DecidableEq ι] in
theorem nsq_eq' (σ v : ι → ℝ) : nsq σ v = ∑ k, v k * (v k / σ k ^ 2) := by
  unfold nsq; refine Finset.sum_congr rfl fun k _ => ?_; rw [div_pow]; ring

theorem SigV_mul {σ v : ι → ℝ} {ω : ℝ} (hσ : ∀ i, σ i ≠ 0) (hb : nsq σ v ≠ 0) (hω : ω ≠ 0) :
    SigV σ v ω * SigVi σ v ω = 1 := by
  ext i j
  simp only [SigV, SigVi, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, sub_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs : ∑ x, (1 - ω ^ 2) / nsq σ v * (v i * v x) * ((1 / ω ^ 2 - 1) / nsq σ v * (v x / σ x ^ 2 * (v j / σ j ^ 2)))
      = (1 - ω ^ 2) / nsq σ v * v i * ((1 / ω ^ 2 - 1) / nsq σ v * (v j / σ j ^ 2)) * ∑ x, v x * (v x / σ x ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hs, ← nsq_eq']
  have hi := hσ i
  have hj := hσ j
  split_ifs with h
  · subst h; field_simp; ring
  · field_simp; ring

theorem SigV_det {σ v : ι → ℝ} {ω : ℝ} (hσ : ∀ i, σ i ≠ 0) (hb : nsq σ v ≠ 0) :
    (SigV σ v ω).det = ω ^ 2 * ∏ i, σ i ^ 2 := by
  have hfac : SigV σ v ω = Matrix.diagonal (fun i => σ i ^ 2) * (1 + Matrix.replicateCol Unit
      (fun i => -((1 - ω ^ 2) / nsq σ v) * (v i / σ i ^ 2)) * Matrix.replicateRow Unit v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [SigV, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      smul_eq_mul, Finset.univ_unique, Finset.sum_singleton]
    have hi := hσ i
    split_ifs with h
    · subst h; field_simp; ring
    · field_simp; ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have : v ⬝ᵥ (fun i => -((1 - ω ^ 2) / nsq σ v) * (v i / σ i ^ 2)) = -((1 - ω ^ 2) / nsq σ v) * nsq σ v := by
    rw [nsq_eq', dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; field_simp; ring

theorem quad_SigVi {σ v : ι → ℝ} {ω : ℝ} (x : ι → ℝ) :
    x ⬝ᵥ (SigVi σ v ω *ᵥ x) = nsq σ x + (1 / ω ^ 2 - 1) * (∑ i, x i * v i / σ i ^ 2) ^ 2 / nsq σ v := by
  have hin : ∀ i, (SigVi σ v ω *ᵥ x) i =
      x i / σ i ^ 2 + (1 / ω ^ 2 - 1) / nsq σ v * (v i / σ i ^ 2) * ∑ j, x j * v j / σ j ^ 2 := by
    intro i
    simp only [SigVi, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp only [dotProduct, hin, mul_add, Finset.sum_add_distrib]
  congr 1
  · unfold nsq; exact Finset.sum_congr rfl fun i _ => by rw [div_pow]; ring
  · set S := ∑ j, x j * v j / σ j ^ 2
    have : ∀ i ∈ Finset.univ, x i * ((1 / ω ^ 2 - 1) / nsq σ v * (v i / σ i ^ 2) * S) =
        ((1 / ω ^ 2 - 1) / nsq σ v * S) * (x i * v i / σ i ^ 2) := fun i _ => by ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring

theorem pdfM_SigV {σ v : ι → ℝ} {ω : ℝ} (hσ : ∀ i, 0 < σ i) (hb : nsq σ v ≠ 0) (hω : 0 < ω) (x : ι → ℝ) :
    pdfM (SigV σ v ω) x = NdV σ ω v x := by
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => (hσ i).ne'
  have hinv : (SigV σ v ω)⁻¹ = SigVi σ v ω := Matrix.inv_eq_right_inv (SigV_mul hσ0 hb hω.ne')
  have hdet : √(SigV σ v ω).det = ω * ∏ i, σ i := by
    rw [SigV_det hσ0 hb, Finset.prod_pow, ← mul_pow, Real.sqrt_sq]
    exact mul_nonneg hω.le (Finset.prod_nonneg fun i _ => (hσ i).le)
  unfold pdfM rhoM NdV
  rw [hinv, quad_SigVi, hdet, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  have h1 : 0 < ∏ i, σ i := Finset.prod_pos fun i _ => hσ i
  have h2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem SigV_psd {σ v : ι → ℝ} {ω : ℝ} (hσ : ∀ i, σ i ≠ 0) (hb : 0 < nsq σ v) (hω1 : ω ^ 2 ≤ 1) :
    (SigV σ v ω - Matrix.diagonal fun i => (ω * σ i) ^ 2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, SigV, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), if_neg h, if_neg (Ne.symm h), mul_comm (v j)]
  · have hin : ∀ i, ((SigV σ v ω - Matrix.diagonal fun i => (ω * σ i) ^ 2) *ᵥ x) i =
        (σ i ^ 2 - (ω * σ i) ^ 2) * x i - (1 - ω ^ 2) / nsq σ v * v i * ∑ j, v j * x j := by
      intro i
      simp only [SigV, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      have : ∀ j ∈ Finset.univ, (1 - ω ^ 2) / nsq σ v * (v i * v j) * x j =
          (1 - ω ^ 2) / nsq σ v * v i * (v j * x j) := fun j _ => by ring
      rw [Finset.sum_congr rfl this]
      ring
    have hq : star x ⬝ᵥ ((SigV σ v ω - Matrix.diagonal fun i => (ω * σ i) ^ 2) *ᵥ x) =
        (1 - ω ^ 2) * ∑ i, (σ i * x i) ^ 2 - (1 - ω ^ 2) / nsq σ v * (∑ i, v i * x i) ^ 2 := by
      simp only [star_trivial, dotProduct, hin, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      · set S := ∑ j, v j * x j
        have : ∀ i ∈ Finset.univ, x i * ((1 - ω ^ 2) / nsq σ v * v i * S) =
            ((1 - ω ^ 2) / nsq σ v * S) * (v i * x i) := fun i _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        ring
    rw [hq]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i / σ i) (fun i => σ i * x i)
    have e1 : ∀ i ∈ Finset.univ, v i / σ i * (σ i * x i) = v i * x i := fun i _ => by
      field_simp [hσ i]
    rw [Finset.sum_congr rfl e1] at cs
    change (∑ i, v i * x i) ^ 2 ≤ nsq σ v * ∑ i, (σ i * x i) ^ 2 at cs
    have hg : 0 ≤ 1 - ω ^ 2 := by linarith
    have : (1 - ω ^ 2) / nsq σ v * (∑ i, v i * x i) ^ 2 ≤ (1 - ω ^ 2) * ∑ i, (σ i * x i) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left cs hg]
    linarith
end Rime.Lemmas.GaussianHints.SplitMaj
