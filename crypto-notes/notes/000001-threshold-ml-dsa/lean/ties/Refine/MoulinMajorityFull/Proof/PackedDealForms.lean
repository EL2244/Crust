import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Bytes.Encoding
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem vectors_two : vectors t 2 = [(false, false, (count t false).1), (true, false, (count t true).1),
    (true, true, (count t true).2)] := by
  simp [vectors, gives]

theorem packing_two_forms (i : Party G) (b : Message G) : (packing t i 2 b).map (·.1) =
    [(false, (toldAt t i (false, false, (count t false).1)).length), (false, (toldAt t i (true, false, (count t true).1)).length),
      (true, (toldAt t i (true, true, (count t true).2)).length), (false, (t.slots - 1) * coverDealings t)] := by
  simp [packing, vectors_two]

theorem pieceAt_two (j : Party G) : (Field.pieceAt t j (.packed 2)).1 =
    [(false, (gotAt t j 2 (false, false, (count t false).1)).length), (false, (gotAt t j 2 (true, false, (count t true).1)).length),
      (true, (gotAt t j 2 (true, true, (count t true).2)).length)] := by
  simp [Field.pieceAt, vectors_two]
end Refine.MoulinMajorityFull.Packed
