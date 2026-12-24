-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.RedrawAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgAll
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckAll
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgSplit
import MoulinMajority.Adaptive.Static.Proof.Packed.RedrawSwap
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeAll
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeAll
open MoulinMajority.Adaptive.Packed
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
theorem swapsPack : SwapsPack :=
  swapsPack_of (shifts sizes) padsMove (Check.held sizes).2.2.2 (Check.held sizes).2.2.1 fun G X hX =>
    have sh := shapes G _ hX.ok _ (Scene.test3 hX)
    ⟨sizes G _ hX.ok, sh, lists sh, fun V => (Prog.splits G _ hX.ok _ V sh).1⟩
end MoulinMajority.Adaptive
