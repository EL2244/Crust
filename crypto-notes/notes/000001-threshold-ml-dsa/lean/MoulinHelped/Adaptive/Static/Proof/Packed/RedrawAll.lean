-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgAll
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckAll
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSplit
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawSwap
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeAll
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeAll
open MoulinHelped.Packed MoulinHelped.Adaptive.Packed
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
theorem swapsPack : SwapsPack :=
  swapsPack_of (shifts sizes) padsMove (Check.held sizes).2.2.2 (Check.held sizes).2.2.1 fun G X hX =>
    have sh := shapes G _ hX.ok _ (Scene.test3 hX)
    ⟨sizes G _ hX.ok, sh, lists sh, fun V => (Prog.splits G _ hX.ok _ V sh).1⟩
end MoulinHelped.Adaptive
