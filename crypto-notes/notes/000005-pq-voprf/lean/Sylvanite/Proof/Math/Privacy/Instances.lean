import Sylvanite.Proof.Math.Privacy.Numeric
import Sylvanite.Proof.Math.Sample.Gauss
/-! # Ladders with the named squared widths give admissible widths -/

namespace Sylvanite.Privacy

open scoped ENNReal
open Spec.Sample Sample

/-- Ladders with the squared widths that the constants name give admissible widths. -/
theorem Consts.widths_of_ladders (c : Consts) {lβ lr lw ly ly' : Ladder}
    (ok : lβ.ok = true ∧ lr.ok = true ∧ lw.ok = true ∧ ly.ok = true ∧ ly'.ok = true)
    (hW : lβ.W = c.Wβ ∧ lr.W = c.Wr ∧ lw.W = c.Ww ∧ ly.W = c.Wy ∧ ly'.W = c.Wy') :
    c.Widths (width lβ / 2 ^ c.κ) (width lr) (width lw) (width ly) (width ly') := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := ok
  obtain ⟨w1, w2, w3, w4, w5⟩ := hW
  have b1 := width_sq_bounds o1; have b2 := width_sq_bounds o2; have b3 := width_sq_bounds o3
  have b4 := width_sq_bounds o4; have b5 := width_sq_bounds o5
  rw [w1] at b1; rw [w2] at b2; rw [w3] at b3; rw [w4] at b4; rw [w5] at b5
  push_cast at b1 b2 b3 b4 b5
  have e : (4 : ℝ) ^ c.κ * (width lβ / 2 ^ c.κ) ^ 2 = width lβ ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm c.κ, pow_mul]; norm_num; field_simp
  have := width_pos o1
  exact ⟨⟨by positivity, width_pos o2, width_pos o3, width_pos o4, width_pos o5⟩,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

end Sylvanite.Privacy
