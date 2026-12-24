import Refine.MoulinBlock.Statement.Programs
import Refine.MoulinBlock.Proof.Program.Rounds
/-! # The places of products, of the constant 1 and of the opened squares -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Classical _root_.Block.Joined.Layout

variable (k : Kind)
/-- The place of a product, and that of the constant 1. -/
def prodAt (x : Pr) : ℕ := 16384 * (k.cts + ((placing k).pair x).val) + k.address (x.sides k).1 % 16384
def oneOf : ℕ := 16384 * (k.cts + k.pairs.length)
def shownOf : List ℕ := (shownSlots k).map fun x => place k (.inr x)
theorem pairs_few : k.pairs.length ≤ 728 := by
  have := (Block.Joined.Placing.placingOk k).pairs.1
  simpa [placing] using this
end Refine.MoulinBlock.Prog
