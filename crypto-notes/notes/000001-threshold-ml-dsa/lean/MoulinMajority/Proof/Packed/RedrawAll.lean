import MoulinMajority.Proof.Packed.AlgAll
import MoulinMajority.Proof.Packed.CheckAll
import MoulinMajority.Proof.Packed.ProgSplit
import MoulinMajority.Proof.Packed.RedrawSwap
import MoulinMajority.Proof.Packed.ShapeAll
import MoulinMajority.Proof.Packed.SizeAll
open MoulinMajority.Packed
namespace MoulinMajority
theorem swapsPack : SwapsPack :=
  swapsPack_of (shifts sizes) padsMove (Check.held sizes).2.2.2 (Check.held sizes).2.2.1 fun G X hX =>
    have sh := shapes G _ hX.ok _ (Scene.test3 hX)
    ⟨sizes G _ hX.ok, sh, lists sh, fun V => (Prog.splits G _ hX.ok _ V sh).1⟩
end MoulinMajority
