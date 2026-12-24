import Flurry.Proof.HintStep
/-! # How a small error in the copy moves through one hint -/
noncomputable section
open Matrix Finset
open scoped MatrixOrder
namespace Flurry.Bridged
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vector `Δ` is at most `z` in the norm of `b⁻¹`, written with no inverse. -/
def Tight (b : Matrix ι ι ℝ) (Δ : ι → ℝ) (z : ℝ) : Prop := ∀ y, y ⬝ᵥ Δ ≤ z * √(y ⬝ᵥ b *ᵥ y)
theorem dot_symm {R : Matrix ι ι ℝ} (h : Rᵀ = R) (w η : ι → ℝ) : w ⬝ᵥ R *ᵥ η = R *ᵥ w ⬝ᵥ η := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]
theorem root_dot {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (w η : ι → ℝ) :
    w ⬝ᵥ CFC.sqrt S *ᵥ η ≤ √(w ⬝ᵥ S *ᵥ w) * √(∑ i, η i ^ 2) := by
  have h0 : (0 : Matrix ι ι ℝ) ≤ S := hS.nonneg
  have t : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [IsHermitian] using (CFC.sqrt_nonneg S).posSemidef.1
  have e : w ⬝ᵥ S *ᵥ w = ∑ i, (CFC.sqrt S *ᵥ w) i ^ 2 := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S h0, ← mulVec_mulVec, dot_symm t]
    simp only [dotProduct, sq]
  rw [dot_symm t, e]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
variable {b C : Matrix ι ι ℝ} {v Δ η : ι → ℝ} {z h : ℝ}
theorem inv_symm (hb : b.PosDef) : b⁻¹ᵀ = b⁻¹ := by simpa [IsHermitian] using hb.inv.1
theorem back_dot (hb : b.PosDef) (a x : ι → ℝ) : b⁻¹ *ᵥ Cᵀ *ᵥ a ⬝ᵥ x = a ⬝ᵥ (C * b⁻¹) *ᵥ x := by
  rw [← dot_symm (inv_symm hb), mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
theorem back_form (hb : b.PosDef) (a : ι → ℝ) : b *ᵥ b⁻¹ *ᵥ Cᵀ *ᵥ a = Cᵀ *ᵥ a := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hb.isUnit), one_mulVec]
theorem form_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (y : ι → ℝ) : 0 ≤ y ⬝ᵥ S *ᵥ y := by
  simpa using hS.dotProduct_mulVec_nonneg y
/-- The error of the point `u`, summed over the places. -/
theorem point_error (hb : b.PosDef) (hS : (diagonal v - C * b⁻¹ * Cᵀ).PosSemidef) {m : ℝ} (hv : ∑ i, v i ≤ m ^ 2) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (t : Tight b Δ z) (hη : √(∑ i, η i ^ 2) ≤ h) :
    ∑ i, |((C * b⁻¹) *ᵥ Δ + CFC.sqrt (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ η) i| ≤ m * (z + h) := by
  set e := (C * b⁻¹) *ᵥ Δ + CFC.sqrt (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ η with he
  let w : ι → ℝ := fun i => if 0 ≤ e i then 1 else -1
  have w1 : ∑ i, |e i| = w ⬝ᵥ e := sum_congr rfl fun i _ => by
    simp only [w]; split_ifs with hi
    · rw [abs_of_nonneg hi, one_mul]
    · rw [abs_of_neg (not_le.1 hi), neg_one_mul]
  have w2 : w ⬝ᵥ diagonal v *ᵥ w = ∑ i, v i := sum_congr rfl fun i _ => by
    simp only [w, mulVec_diagonal]; split_ifs <;> ring
  have p1 := form_nonneg hS w
  have p2 := form_nonneg (psd_conj C hb.inv.posSemidef) w
  have s : w ⬝ᵥ (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ w = ∑ i, v i - w ⬝ᵥ (C * b⁻¹ * Cᵀ) *ᵥ w := by
    rw [sub_mulVec, dotProduct_sub, w2]
  have a1 := t (b⁻¹ *ᵥ Cᵀ *ᵥ w)
  rw [back_form hb, back_dot hb, back_dot hb, mulVec_mulVec] at a1
  have a2 := root_dot hS w η
  have r1 : √(w ⬝ᵥ (C * b⁻¹ * Cᵀ) *ᵥ w) ≤ m := Real.sqrt_le_iff.2 ⟨hm, by linarith⟩
  have r2 : √(w ⬝ᵥ (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ w) ≤ m := Real.sqrt_le_iff.2 ⟨hm, by linarith⟩
  rw [w1, he, dotProduct_add]
  have := mul_le_mul_of_nonneg_left r1 hz
  have := mul_le_mul r2 hη (Real.sqrt_nonneg _) hm
  linarith
/-- The error of the copy after the hint, in the norm of the precision that is left. -/
theorem Tight.step (hb : b.PosDef) (hv : ∀ i, 0 < v i) (hS : (diagonal v - C * b⁻¹ * Cᵀ).PosSemidef) (hz : 0 ≤ z)
    (t : Tight b Δ z) (hη : √(∑ i, η i ^ 2) ≤ h) : Tight (b - Cᵀ * diagonal v⁻¹ * C)
      (Δ - (Cᵀ * diagonal v⁻¹) *ᵥ ((C * b⁻¹) *ᵥ Δ + CFC.sqrt (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ η)) (z + h) := fun y => by
  set a := diagonal v⁻¹ *ᵥ C *ᵥ y with ha
  have bs : bᵀ = b := by simpa [IsHermitian] using hb.1
  have da : diagonal v *ᵥ a = C *ᵥ y := funext fun i => by
    simp only [ha, mulVec_diagonal, Pi.inv_apply]; rw [← mul_assoc, mul_inv_cancel₀ (hv i).ne', one_mul]
  have ya (x : ι → ℝ) : y ⬝ᵥ (Cᵀ * diagonal v⁻¹) *ᵥ x = a ⬝ᵥ x := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_symm (diagonal_transpose _)]
  have yc : y ⬝ᵥ Cᵀ *ᵥ a = a ⬝ᵥ C *ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have a1 := t (y - b⁻¹ *ᵥ Cᵀ *ᵥ a)
  have a2 := root_dot hS (-a) η
  have p1 := form_nonneg hb.posSemidef (y - b⁻¹ *ᵥ Cᵀ *ᵥ a)
  have p2 := form_nonneg hS (-a)
  have sum : (y - b⁻¹ *ᵥ Cᵀ *ᵥ a) ⬝ᵥ b *ᵥ (y - b⁻¹ *ᵥ Cᵀ *ᵥ a) + -a ⬝ᵥ (diagonal v - C * b⁻¹ * Cᵀ) *ᵥ -a =
      y ⬝ᵥ (b - Cᵀ * diagonal v⁻¹ * C) *ᵥ y := by
    have k : b⁻¹ *ᵥ Cᵀ *ᵥ a ⬝ᵥ b *ᵥ y = a ⬝ᵥ C *ᵥ y := by rw [dot_symm bs, back_form hb, dotProduct_comm, yc]
    rw [mulVec_sub, back_form hb, sub_dotProduct, dotProduct_sub, dotProduct_sub, k, yc, back_dot hb, mulVec_mulVec, mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, sub_mulVec, dotProduct_sub, da, sub_mulVec, dotProduct_sub, ← mulVec_mulVec y, ya]
    ring
  have h0 : 0 ≤ h := (Real.sqrt_nonneg _).trans hη
  have r1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum ▸ le_add_of_nonneg_right p2)) hz
  have r2 := mul_le_mul (Real.sqrt_le_sqrt (sum ▸ le_add_of_nonneg_left p1)) hη (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sub_dotProduct, back_dot hb] at a1
  rw [neg_dotProduct] at a2
  rw [dotProduct_sub, ya, dotProduct_add]
  linarith
theorem Tight.sub {ζ : ι → ℝ} (t : Tight b Δ z) (t' : Tight b ζ h) : Tight b (Δ - ζ) (z + h) := fun y => by
  have := t' (-y)
  rw [neg_dotProduct, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at this
  rw [dotProduct_sub, add_mul]; linarith [t y]
/-- At a diagonal precision. -/
theorem tight_diagonal {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (hz : 0 ≤ z) (h : ∑ i, Δ i ^ 2 / β i ≤ z ^ 2) : Tight (diagonal β) Δ z := fun y => by
  have e : y ⬝ᵥ Δ = ∑ i, Δ i / √(β i) * (√(β i) * y i) := sum_congr rfl fun i _ => by
    have := (Real.sqrt_pos.2 (hβ i)).ne'; field_simp
  have f : y ⬝ᵥ diagonal β *ᵥ y = ∑ i, (√(β i) * y i) ^ 2 := sum_congr rfl fun i _ => by
    rw [mulVec_diagonal, mul_pow, Real.sq_sqrt (hβ i).le]; ring
  rw [e, f]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hz, ?_⟩) (Real.sqrt_nonneg _))
  simpa only [div_pow, Real.sq_sqrt (hβ _).le] using h
end Flurry.Bridged
