import Graupel.Adaptive.Proof.CentreTop
import Graupel.Adaptive.Proof.Wired
/-! # From a bare centre to the simulator's box -/
noncomputable section
namespace Graupel.Adaptive.Centre
open Classical Function Common

theorem centre_cast (N : ℕ) [NeZero N] (y : ℤ) (o : ℝ) : centre N y o = wrap (2 ^ 11) (2 ^ 11 * y / (N * P) + o) := by
  have : (N : ℝ) ≠ 0 := NeZero.ne _
  have : (P : ℝ) ≠ 0 := NeZero.ne _
  have e : ((y : Fine N).val : ℝ) = y - (N * P : ℕ) * (y / (N * P : ℕ) : ℤ) := by
    rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]; push_cast; rfl
  rw [centre, e, ← wrap_add _ _ (y / (N * P : ℕ))]
  congr 1
  push_cast; field_simp; ring
theorem feeds : Feeds := fun N _ M o => by
  have : (N : ℝ) ≠ 0 := NeZero.ne _
  rw [lockError, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun w => ?_)
  rw [fine_add, centre_cast, comp]
  congr 1
  simp only [gridPoint, P]; push_cast; field_simp; ring
theorem masks : Masks := fun N _ o z ⟨c, hc⟩ => by
  have : (N : ℝ) ≠ 0 := NeZero.ne _
  have : (P : ℝ) ≠ 0 := NeZero.ne _
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight ((c * P * z : ℤ) : Fine N)), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun Y => ?_)
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective Y
  simp only [comp, Equiv.coe_addRight]
  rw [← Int.cast_add, centre_cast, centre_cast]
  congr 1
  have e : (N : ℝ) = 2 ^ 11 * c := by exact_mod_cast hc
  have c0 : (c : ℝ) ≠ 0 := fun h => by simp [e, h] at *
  rw [e]; push_cast; field_simp; ring
end Graupel.Adaptive.Centre
