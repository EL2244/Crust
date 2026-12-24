import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.SaltedLate
/-! # Part A: salts -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (digestReads)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Cells
export Glaze.Game.Quantum.Argument.Cells (Place)
end Glaze.Game.At228.Quantum.Argument.Cells
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Common hiding Vec
open Cells

theorem salted : Salted := fun Γ C cap m v D row b hm => by
  have := Hop.keysApart B32 (Place Γ) (Filled Γ) (fun _ => Dig) lies (fun _ => Common.unif Dig) ((saltLayer C cap).run fun _ => D)
    (v.under (max · 1) (digestReads 0 m cap)) (fun _ _ _ (a : _ = _) (a' : _ = _) => a.symm.trans a')
    (by convert keyed_bounds C cap m b hm using 2 with x; cases x <;> rfl)
  have card : (Fintype.card B32 : ℝ) = 2 ^ 256 := by norm_num [B32]
  simp only [Gains.under, card, max_self, zero_add, one_mul] at this
  exact (Real.sqrt_le_sqrt (zero_le_early row C cap D)).trans
    (this.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (late_le_one row C cap D) _)) _))

end Glaze.Game.At228.Quantum.Argument
