import MoulinHelped.Proof.Packed.AlgAll
import MoulinHelped.Proof.Packed.CheckAll
import MoulinHelped.Proof.Packed.ProgSplit
import MoulinHelped.Proof.Packed.RedrawSwap
import MoulinHelped.Proof.Packed.ShapeAll
import MoulinHelped.Proof.Packed.SizeAll
open MoulinHelped.Packed
namespace MoulinHelped
theorem swapsPack : SwapsPack :=
  swapsPack_of (shifts sizes) padsMove (Check.held sizes).2.2.2 (Check.held sizes).2.2.1 fun G X hX =>
    have sh := shapes G _ hX.ok _ (Scene.test3 hX)
    ⟨sizes G _ hX.ok, sh, lists sh, fun V => (Prog.splits G _ hX.ok _ V sh).1⟩
end MoulinHelped
