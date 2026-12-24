import Glaze.Game.Quantum.Proof.Argument.SaltedLate
/-! # Part A: salts -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Common hiding Vec
open Cells

theorem salted : Salted := fun Γ C cap m v D row b hm => by
  have := Hop.keysApart B24 (Place Γ) (Filled Γ) (fun _ => Dig) lies (fun _ => Common.unif Dig) ((saltLayer C cap).run fun _ => D)
    (v.under (max · 1) (digestReads 0 m cap)) (fun _ _ _ (a : _ = _) (a' : _ = _) => a.symm.trans a')
    (by convert keyed_bounds C cap m b hm using 2 with x; cases x <;> rfl)
  have card : (Fintype.card B24 : ℝ) = 2 ^ 192 := by norm_num [B24]
  simp only [Gains.under, card, max_self, zero_add, one_mul] at this
  exact (Real.sqrt_le_sqrt (zero_le_early row C cap D)).trans
    (this.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (late_le_one row C cap D) _)) _))

end Glaze.Game.Quantum.Argument
