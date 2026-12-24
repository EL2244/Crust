import Rime.Proof.Lemmas.Hybrids.Defs

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.Hybrids.GP

section wP
variable {α : Type}

theorem wP_apply [Inhabited α] {f : α → ℝ≥0∞} (h0 : ∑' a, f a ≠ 0) (h1 : ∑' a, f a ≠ ∞) (a : α) :
    wP f a = f a / ∑' b, f b := by
  unfold wP; rw [dif_pos ⟨h0, h1⟩, PMF.normalize_apply, div_eq_mul_inv]

theorem tsum_ite_le (E : α → Prop) (f : α → ℝ≥0∞) :
    ∑' a, (if E a then f a else 0) ≤ ∑' a, f a :=
  ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp

theorem cond_wP_apply [Inhabited α] {f : α → ℝ≥0∞} (E : α → Prop) (h0 : ∑' a, f a ≠ 0) (h1 : ∑' a, f a ≠ ∞)
    (hE0 : ∑' a, (if E a then f a else 0) ≠ 0) (a : α) :
    cond (wP f) E a = (if E a then f a else 0) / ∑' b, (if E b then f b else 0) := by
  have hE1 : ∑' a, (if E a then f a else 0) ≠ ∞ := ne_top_of_le_ne_top h1 (tsum_ite_le E f)
  have key : ∀ b, (if E b then wP f b else 0) = (if E b then f b else 0) * (∑' c, f c)⁻¹ := fun b => by
    split_ifs <;> simp [wP_apply h0 h1, div_eq_mul_inv]
  unfold cond
  simp_rw [key]
  have hi0 : (∑' c, f c)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h1
  have hi1 : (∑' c, f c)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have s0 : ∑' b, (if E b then f b else 0) * (∑' c, f c)⁻¹ ≠ 0 := by
    rw [ENNReal.tsum_mul_right]; exact mul_ne_zero hE0 hi0
  have s1 : ∑' b, (if E b then f b else 0) * (∑' c, f c)⁻¹ ≠ ∞ := by
    rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_ne_top hE1 hi1
  rw [wP_apply s0 s1, ENNReal.tsum_mul_right, ENNReal.mul_div_mul_right _ _ hi0 hi1]

theorem tsum_fiber {β : Type} [Fintype β] (g : α → β) (f : α → ℝ≥0∞) :
    ∑' a, f a = ∑ b, ∑' a, (if g a = b then f a else 0) := by
  calc ∑' a, f a = ∑' a, ∑' b, (if g a = b then f a else 0) := tsum_congr fun a => by
        rw [tsum_fintype, Finset.sum_ite_eq Finset.univ (g a) (fun _ => f a)]; simp
    _ = ∑' b, ∑' a, (if g a = b then f a else 0) := ENNReal.tsum_comm
    _ = _ := tsum_fintype _

end wP

section gauss
variable {κ : Type} [Fintype κ]

noncomputable def Nw (σ u : κ → ℝ) (z : κ → ℤ) : ℝ≥0∞ := ENNReal.ofReal (Nd σ fun j => (z j : ℝ) - u j)

noncomputable def Cn (σ : κ → ℝ) : ℝ := ∏ i, (σ i * √(2 * Real.pi))⁻¹

theorem Cn_pos {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) : 0 < Cn σ :=
  Finset.prod_pos fun i _ => inv_pos.2 (mul_pos (hσ i) (Real.sqrt_pos.2 (by positivity)))

theorem Nd_eq (σ x : κ → ℝ) : Nd σ x = Cn σ * rho σ x := rfl

theorem Nd_nonneg {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) (x : κ → ℝ) : 0 ≤ Nd σ x :=
  mul_nonneg (Cn_pos hσ).le (Real.exp_pos _).le

theorem Nd_mul {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) {k : ℝ} (hk : 0 < k) (x y : κ → ℝ) :
    Nd σ x * Nd (fun i => √k * σ i) y =
      Nd (fun i => √(k + 1) * σ i) (fun i => x i + y i) *
        Nd (fun i => σ i * √(k / (k + 1))) (fun i => x i - (x i + y i) / (k + 1)) := by
  have hk1 : 0 < k + 1 := by linarith
  have sk : 0 < √k := Real.sqrt_pos.2 hk
  have sk1 : 0 < √(k + 1) := Real.sqrt_pos.2 hk1
  have skk : 0 < √(k / (k + 1)) := Real.sqrt_pos.2 (div_pos hk hk1)
  have e1 : √(k + 1) * √(k / (k + 1)) = √k := by
    rw [← Real.sqrt_mul hk1.le, mul_div_cancel₀ _ hk1.ne']
  have sq1 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have sq2 : √(k + 1) ^ 2 = k + 1 := Real.sq_sqrt hk1.le
  have sq3 : √(k / (k + 1)) ^ 2 = k / (k + 1) := Real.sq_sqrt (div_pos hk hk1).le
  simp only [Nd, rho, nsq]
  have hC : (∏ i, (σ i * √(2 * Real.pi))⁻¹) * ∏ i, (√k * σ i * √(2 * Real.pi))⁻¹ =
      (∏ i, (√(k + 1) * σ i * √(2 * Real.pi))⁻¹) * ∏ i, (σ i * √(k / (k + 1)) * √(2 * Real.pi))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_inv, ← mul_inv]
    congr 1
    have : √k = √(k + 1) * √(k / (k + 1)) := e1.symm
    rw [this]; ring
  have hE : -(∑ i, (x i / σ i) ^ 2) / 2 + -(∑ i, (y i / (√k * σ i)) ^ 2) / 2 =
      -(∑ i, ((x i + y i) / (√(k + 1) * σ i)) ^ 2) / 2 +
        -(∑ i, ((x i - (x i + y i) / (k + 1)) / (σ i * √(k / (k + 1)))) ^ 2) / 2 := by
    have : ∀ i, (x i / σ i) ^ 2 + (y i / (√k * σ i)) ^ 2 =
        ((x i + y i) / (√(k + 1) * σ i)) ^ 2 +
          ((x i - (x i + y i) / (k + 1)) / (σ i * √(k / (k + 1)))) ^ 2 := fun i => by
      have hs := (hσ i).ne'
      rw [div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, sq1, sq2, sq3]
      field_simp
      ring
    rw [← add_div, ← add_div, ← neg_add, ← neg_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    simp_rw [this]
  calc (∏ i, (σ i * √(2 * Real.pi))⁻¹) * Real.exp (-(∑ i, (x i / σ i) ^ 2) / 2) *
        ((∏ i, (√k * σ i * √(2 * Real.pi))⁻¹) * Real.exp (-(∑ i, (y i / (√k * σ i)) ^ 2) / 2))
      = ((∏ i, (σ i * √(2 * Real.pi))⁻¹) * ∏ i, (√k * σ i * √(2 * Real.pi))⁻¹) *
          Real.exp (-(∑ i, (x i / σ i) ^ 2) / 2 + -(∑ i, (y i / (√k * σ i)) ^ 2) / 2) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [hC, hE, Real.exp_add]; ring

end gauss

end Rime.Lemmas.Hybrids.GP
