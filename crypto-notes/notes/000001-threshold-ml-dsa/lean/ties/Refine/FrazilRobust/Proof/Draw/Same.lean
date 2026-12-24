import Refine.FrazilRobust.Statement.Draw
import Refine.FrazilRobust.Proof.Draw.Base
import Refine.Frazil.Proof.Draw
/-! # Loops that are those of the crate frazil -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)

theorem N_eq : draw.N = frazil.draw.N := by simp [draw.N, frazil.draw.N]
theorem split_eq : @draw.split = @frazil.draw.split := rfl
theorem mend_q_eq [X : Ext] : @draw.mend_q X = @frazil.draw.mend_q X.toFrazil := rfl
theorem add_scaled_eq : @draw.add_scaled = @frazil.draw.add_scaled := rfl
theorem add_planes_eq : @draw.add_planes = @frazil.draw.add_planes := by
  unfold draw.add_planes draw.add_planes_loop draw.add_planes_loop.body; rw [N_eq]; rfl
theorem add_rounded_eq : @draw.add_rounded = @frazil.draw.add_rounded := by
  unfold draw.add_rounded; rw [N_eq]; rfl
theorem fold_q_eq : @draw.fold_q = @frazil.draw.fold_q := rfl
theorem fold_halves_eq : @draw.fold_halves = @frazil.draw.fold_halves := by
  unfold draw.fold_halves; rw [N_eq]; rfl
theorem by_place_eq : @draw.by_place = @frazil.draw.by_place := rfl
theorem turn_eq : @draw.Task.add_kit_loop = @frazil.draw.Task.add_kit_loop := rfl
theorem N_val : draw.N.val = 256 := by simp [draw.N]
theorem HALF_val : draw.HALF.val = 25 := by simp [draw.HALF]
theorem BITS_val : draw.BITS.val = 17 := by simp [draw.BITS]

end Refine.FrazilRobust.Proof.Values
