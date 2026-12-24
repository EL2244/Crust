import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.Packed.Check
open Classical Finset Moulin.Proof
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} (t : Task G)

theorem four_le_count (b : Bool) : 8 ≤ (count t b).1 := by
  unfold count; split_ifs <;> omega
end MoulinMajority.Packed.Check
