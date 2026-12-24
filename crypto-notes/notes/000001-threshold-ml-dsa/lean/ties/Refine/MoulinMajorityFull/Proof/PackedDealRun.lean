import Refine.MoulinMajorityFull.Proof.PackedDealRunDeal
import Refine.MoulinMajorityFull.Proof.PackedDealRunField
import Refine.MoulinMajorityFull.Proof.PackedDealRunTake
open Rust MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

@[step] theorem dealing_spec {x : link.Link} {H : Here G} {s : Stage} (hr : DealReady x H s) {d : packed.deal.PackedDeals}
    (hd : DealsIs d H.l.task) :
    packed.deal.dealing x d ⦃ r => MadeIs r.1 H.l.task H.l.party H.own ∧
      bytes r.2.1.val = entryBytes H.l.task H.l.party (packBody H.l.task H.l.party H.own) ∧
      wordsP r.2.2 = (List.range (H.l.task.slots * coverDealings H.l.task)).map (fun e => tie H.l.task H.l.party H.own (e / H.l.task.slots) (e % H.l.task.slots)) ∧
      OkP r.2.2 ⦄ := by
  exact dealing_core hr hd

@[step] theorem deal_packed_spec {x : link.Link} {H : Here G} {s : Stage} (hr : DealReady x H s) {d : packed.deal.PackedDeals}
    (hd : DealsIs d H.l.task) :
    packed.deal.deal_packed x d ⦃ r => MadeIs r.1 H.l.task H.l.party H.own ∧
      bytes r.2.val = entryBytes H.l.task H.l.party (packBody H.l.task H.l.party H.own) ⦄ := by
  unfold packed.deal.deal_packed
  step with dealing_core hr hd as ⟨made, entry, ties, h1, h2, h3, h4⟩
  exact ⟨h1, h2⟩

@[step] theorem take_packed_spec {x : link.Link} {H : Here G} {s : Stage} (hr : DealReady x H s) {d : packed.deal.PackedDeals}
    (hd : DealsIs d H.l.task) {made : packed.deal.Made} (hm : MadeIs made H.l.task H.l.party H.own) (sums : Slice U8)
    (y : Bool → Vals) (hs : bytes sums.val = (Byte.givenParts H.l.task H.l.party 2 y).flatten) (o : PartyState G) (hk : o.streams = H.own.streams)
    (hh : ∀ b n, n < max (count H.l.task b).1 (count H.l.task b).2 → o.received b H.l.party n = placed H.l.task H.l.party 2 (bytes sums.val) b n) :
    packed.deal.take_packed x d made sums ⦃ p =>
      Holds H.l.task true true (fun b n => (Packed.points H.l.task H.l.party o b n).1) (fun n => (Packed.points H.l.task H.l.party o true n).2)
        (covers H.l.task H.l.party o) p.plain p.kept p.kept_q p.covers ∧ LayoutIs p.layout H.l.task ⦄ :=
  take_core hr hd hm sums y hs o hk hh

@[step] theorem pack_field_spec (_hw64 : System.Platform.numBits = 64) {t : MoulinMajority.Task G} (ht : Ok t) {c : quorum.Quorum}
    (hc : QuorumIs c t) {d : alloc.sync.Arc packed.deal.PackedDeals} (hd : DealsIs d.val t) :
    packed.deal.pack_field c d ⦃ f => FieldIs t 1 false f (.packed 2) ∧ f.packing.val.deals = some d ∧ f.entry.val = [] ∧
      f.other_entry.val = [] ⦄ := by
  exact pack_field_core ht hc hd
end Refine.MoulinMajorityFull.Packed
