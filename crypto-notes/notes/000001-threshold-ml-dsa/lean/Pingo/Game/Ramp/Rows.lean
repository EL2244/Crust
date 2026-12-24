import Pingo.Game.Ramp
/-! The numbers of the ten rows on a ramp. -/
noncomputable section
namespace Pingo.Game.Ramp
open Finset Common Pingo.Ramp Coin

/-- `1/ϱ²` and `1/v₀` as fractions. -/
def precise (H M c v w : ℕ) : ℚ × ℚ := (1 / (H * v) + c ^ 2 / (M * w), 1 / v + c / w)
/-- The checks on one part, for the width `x` in steps. -/
def Part (ρ : Row) (s v w : ℕ) (x : ℚ) : Prop :=
  let p := precise ((ρ.N - ρ.f).choose (holders ρ)) ((ρ.N - ρ.f).choose s) ((holders ρ).choose s) v w
  0 < v ∧ 0 < w ∧ 1.00005 * x ^ 2 ≤ p.1⁻¹ ∧ p.1⁻¹ ≤ 1.0007 * x ^ 2 ∧ p.2 ≤ 1 / 18
instance (ρ s v w x) : Decidable (Part ρ s v w x) := by unfold Part; infer_instance
instance : DecidableEq Pingo.Ramp := fun a b => decidable_of_iff (a.s = b.s ∧ a.piece = b.piece ∧ a.noise = b.noise ∧ a.beta = b.beta)
  (by cases a; cases b; simp)
theorem checks : ∀ ρ ∈ rows, ρ.key = .ramp → let K := rampOf ρ
    ((ρ.N, ρ.active), K) ∈ ramps ∧ K.beta.length = K.s ∧ (0 < K.s ∧ K.s < holders ρ) ∧
    Part ρ K.s K.piece.1 K.noise.1 (1024 * 7.2) ∧ Part ρ K.s K.piece.2 K.noise.2 (1024 * 1.475) := by decide +kernel
theorem spread_cast (H M c v w : ℕ) : spread H M c v w = ((precise H M c v w).1⁻¹ : ℚ) := by simp [spread, precise]

theorem rampRows : RampRows := by
  refine ⟨fun ρ row ramp => ?_, by decide +kernel, by decide⟩
  obtain ⟨mem, len, size, ⟨v1, w1, l1, u1, b1⟩, v2, w2, l2, u2, b2⟩ := checks ρ row ramp
  have up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
  have l1 := up l1; have l2 := up l2; have u1 := up u1; have u2 := up u2; have b1 := up b1; have b2 := up b2
  rw [← spread_cast] at l1 l2
  rw [← spread_cast] at u1 u2
  simp only [precise] at b1 b2
  push_cast at l1 l2 u1 u2 b1 b2
  refine ⟨mem, len, fun a a1 a2 a3 a4 => ⟨size, ⟨a1, a3, v1, v2, w1, w2⟩, ⟨le_trans ?_ l1, le_trans ?_ l2⟩, b1, b2⟩,
    ⟨(le_div_iff₀ (by norm_num)).2 l1, (div_le_iff₀ (by norm_num)).2 u1⟩, (le_div_iff₀ (by norm_num)).2 l2,
    (div_le_iff₀ (by norm_num)).2 u2⟩ <;> nlinarith
theorem unforgeableRamp (u : ToKeyOnly) : UnforgeableRamp := unforgeableRamp_of u rampRows
end Pingo.Game.Ramp
