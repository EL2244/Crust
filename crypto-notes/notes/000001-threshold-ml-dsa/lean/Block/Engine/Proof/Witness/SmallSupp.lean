import Block.Engine.Proof.BaseEach
import MoulinUnaided.Proof.EngineWitness.SmallSupp
open Common.Coin Shared.Games.Engine MoulinBlock.Engine Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Dist.pmf_small Dist.pmf_wide lawOf_built)
export MoulinUnaided.Engine (Witness.Small.Can Witness.Small.Can.pure Witness.Small.Table.one_mem_small
  Witness.Small.Table.zero_mem_draw Witness.Small.Table.zero_mem_value)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small.Table
open Classical Finset
open Moulin.Sampler (c m r)
open Shared.Games.Engine (sizeOf signed one_le_Z r_pos draw_zero draw_apply c_succ c_anti size_low size_high)
variable {s : ℝ} {K n : ℕ}
end MoulinBlock.Engine.Witness.Small.Table
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
variable {G : Setup} {Q' α β ι : Type} {R : Q' → Type} {a : (x : Q') → PMF (R x)}
attribute [local irreducible] poly co In elt

theorem can_draw_zero (l : Moulin.Engine.Dist) : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) l) 0 := by
  rw [Can, ← lawD_eq, lawD_draw]
  cases l with
  | small => rw [Dist.pmf_small]; exact Table.zero_mem_draw
  | wide i last => rw [Dist.pmf_wide]; exact Table.zero_mem_value Table.zero_mem_draw _
  | around s c => rw [← lawOf_built (portLaw (G := G) false)]; exact Can.pure 0
theorem can_draw_one : Can (portLaw false) (MoulinBlock.Engine.draw (G := G) .small) 1 := by
  rw [Can, ← lawD_eq, lawD_draw, Dist.pmf_small]; exact Table.one_mem_small
theorem can_cube_zero {Λ : ℕ} (h : 0 < Λ) : Can (portLaw false) (interval (G := G) Λ) 0 := by
  rw [Can, PMF.mem_support_iff, lawOf_cube _ h, if_pos (by omega)]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
end MoulinBlock.Engine.Witness.Small
