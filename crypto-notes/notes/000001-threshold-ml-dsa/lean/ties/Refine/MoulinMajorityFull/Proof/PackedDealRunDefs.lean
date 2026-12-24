import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedProgBase
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def PackUnspent (H : Here G) : Prop := let t := H.l.task; ∀ j ∈ t.partners H.l.party,
  ∀ z ∈ [("point", false, false, ceilDiv (count t false).1 (Packed.width t)), ("point", true, false, ceilDiv (count t true).1 (Packed.width t)),
    ("point", true, true, ceilDiv (count t true).2 (Packed.width t)), ("deal", false, false, coverDealings t)],
  (runStream t H.runs H.l.party z.1 H.l.party j (dealMore z.2.1 z.2.2.1)).Unspent' (modulus z.2.2.1) 0 z.2.2.2 ∧
  (runStream t H.runs H.l.party z.1 j H.l.party (dealMore z.2.1 z.2.2.1)).Unspent' (modulus z.2.2.1) 0 z.2.2.2

def dealOwnAt (t : MoulinMajority.Task G) (i : Party G) (b : Bool) : ℕ := if i ∈ holders t b then G.point i else 0
def packBody (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Message G := { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o }

structure MadeIs (made : packed.deal.Made) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Prop where
  (plain : wordsP made.plain = (List.range (dealingsN (Packed.width t) (count t false).1)).map fun g =>
    (Packed.poly t i o false (dealOwnAt t i false) g).1)
  (kept : wordsP made.kept = (List.range (dealingsN (Packed.width t) (count t true).1)).map fun g =>
    (Packed.poly t i o true (dealOwnAt t i true) g).1)
  (kept_q : wordsQ made.kept_q = (List.range (dealingsN (Packed.width t) (count t true).2)).map fun g =>
    (Packed.poly t i o true (dealOwnAt t i true) g).2)
  (covers : wordsP made.covers = (List.range (coverDealings t)).map fun g => (cover t i o i g).1)
  (ok : OkP made.plain ∧ OkP made.kept ∧ OkQ made.kept_q ∧ OkP made.covers)

structure DealReady (x : link.Link) (H : Here G) (s : Stage) : Prop where
  (ok : G.Ok) (fits : LinkFits H.l.task) (link : LinkIs x H s) (open' : s ≠ .committed) (n : H.l.n ≠ 0) (packed : Ok H.l.task)
  (keys : DealKeys H false ∧ DealKeys H true) (unspent : PackUnspent H)
  (runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (wide : System.Platform.numBits = 64)

end Refine.MoulinMajorityFull.Packed
