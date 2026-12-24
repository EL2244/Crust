import Refine.MoulinMajorityFull.Proof.CoordinatorField
import Refine.MoulinMajorityFull.Proof.CoordinatorIsBase
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import MoulinMajority.Proof.CallFormCut
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G} {i j : Party G}

def routeOf (c : wire.Field) : wire.Route := match c.kind.val with
  | 0 => .Listed | 1 => .Summed | 2 => .Echo c.name | 3 => .Direct | 4 => .Dealt | 5 => .Told | 6 => .Kept | 7 => .Added | 8 => .Spread c.name
  | 9 => .Pack | _ => .Give
def Spans (t : MoulinMajority.Task G) (r : core.ops.range.Range Usize) (l : List (Party G)) : Prop :=
  r.start.val ≤ r.end.val ∧ r.end.val ≤ t.partyList.length ∧ l = (t.partyList.take r.end.val).drop r.start.val
def tagged : MoulinMajority.Field G → Bool | .echo .. | .batched .. => true | _ => false
namespace Out
theorem news (h : QuorumFits c t) : t.receiverList = [] := ByteBlame.Road.batch_news h.batch
theorem parties (h : QuorumFits c t) : allParties t = t.partyList := by rw [allParties, news h, List.append_nil]
theorem few (h : QuorumFits c t) : t.partyList.length ≤ 128 := by
  have : (t.partyList.map G.point).toFinset ⊆ Finset.Icc 1 128 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact Finset.mem_Icc.2 (h.ok.1 j)
  have u := Finset.card_le_card this
  rwa [List.toFinset_card_of_nodup ((olds_nodup t).map_on fun _ a _ b => (h.ok.2 t.committee).1.injOn (h.batch.1.1 (mem_olds.1 a))
    (h.batch.1.1 (mem_olds.1 b))), List.length_map, Nat.card_Icc] at u
theorem wide (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw]
theorem small (h : QuorumFits c t) : Small t := by
  have := olds_length_ge h.ok h.batch.1
  have := few h
  have := wide h.wide
  rw [Small, news h, List.append_nil]; omega
theorem party (h : QuorumFits c t) {p} (hp : At t p j) : ∃ u : p.val < (allParties t).length, (allParties t)[p.val] = j := by
  rw [parties h]; exact List.getElem?_eq_some_iff.1 hp
theorem side (h : QuorumFits c t) {p} (hp : At t p j) (s) : inSide t s p.val ↔ j ∈ sideParties t s := by
  obtain ⟨u, rfl⟩ := party h hp; exact inSide_iff h.batch.1 s u
theorem side_le (h : QuorumFits c t) (s) : (sideParties t s).length ≤ 128 := by
  have := few h
  rw [← placesOf_parties, news h]; simp; omega
theorem quorum_len (h : QuorumFits c t) : c.len ⦃ r => r.val = t.partyList.length ⦄ :=
  spec_mono (quorum_len_spec h.is (small h)) fun r e => by rw [e, news h]; rfl
theorem places (h : QuorumFits c t) (s : Side) : c.places s ⦃ r => Spans t r (partiesOn t s) ⦄ :=
  spec_mono (quorum_places_spec h.is (small h) s) fun r ⟨a, b⟩ => ⟨by rw [a, b]; exact placesOf_le t s,
    by rw [b, ← parties h]; exact placesOf_le_length t s, by rw [partiesOn, ← placesOf_parties, a, b, news h, List.append_nil, List.drop_take]⟩
theorem point (h : QuorumFits c t) {p} (hp : At t p j) : c.point p ⦃ r => r.val = G.point j ⦄ := by
  obtain ⟨u, rfl⟩ := party h hp; exact quorum_point_spec h.ok (fun k a => by simp [news h] at a) h.is p u
theorem number (h : QuorumFits c t) {p} (hp : At t p j) : c.number p ⦃ r => r.val = t.number j ⦄ := by
  obtain ⟨u, rfl⟩ := party h hp; exact quorum_number_spec h.ok h.batch.1 (fun k a => by simp [news h] at a) h.is p u
theorem partners (h : QuorumFits c t) {p} (hp : At t p j) : c.partners p ⦃ r => Rust.nats r.val = (t.partners j).map t.partyList.idxOf ⦄ := by
  obtain ⟨u, rfl⟩ := party h hp
  refine spec_mono (quorum_partners_spec h.is (small h) p) fun r e => ?_
  have := partnersOf_parties h.batch.1 u
  rw [e]
  generalize partnersOf t p.val = a, t.partners _ = b at this
  rw [parties h] at this
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at this
    | cons y b =>
      obtain ⟨v, w⟩ := List.cons.inj this
      obtain ⟨z, rfl⟩ := List.getElem?_eq_some_iff.1 v
      rw [List.map_cons, (olds_nodup t).idxOf_getElem, ih b w]
theorem route_eq (fl : wire.Field) : MoulinMajorityFull.routeOf fl = routeOf fl := by
  rw [MoulinMajorityFull.routeOf, routeOf]
  split <;> first | (simp only [*]; rfl) | skip
  split <;> first | rfl | (exfalso; rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 _ u; first
    | exact a0 (UScalar.eq_of_val_eq u) | exact a1 (UScalar.eq_of_val_eq u) | exact a2 (UScalar.eq_of_val_eq u) | exact a3 (UScalar.eq_of_val_eq u)
    | exact a4 (UScalar.eq_of_val_eq u) | exact a5 (UScalar.eq_of_val_eq u) | exact a6 (UScalar.eq_of_val_eq u) | exact a7 (UScalar.eq_of_val_eq u)
    | exact a8 (UScalar.eq_of_val_eq u) | exact a9 (UScalar.eq_of_val_eq u))
theorem route (fl : wire.Field) : fl.route = ok (routeOf fl) := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (field_route_spec fl)
  rw [e, route_eq]
theorem field_clone (fl : wire.Field) : wire.Field.Insts.CoreCloneClone.clone fl = ok fl := by
  obtain ⟨v, e, u⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := fl.named.slice) fun _ _ => rfl)
  have nm : alloc.vec.CloneVec.clone core.clone.CloneU8 fl.named = ok fl.named := by simp [alloc.vec.CloneVec.clone, e, ← u]
  simp [wire.Field.Insts.CoreCloneClone.clone, MoulinMajorityFull.vector_clone, wire.Name.Insts.CoreCloneClone.clone, Side.Insts.CoreCloneClone.clone, Std.lift,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, nm]
theorem vector_clone (v : wire.Vector) : wire.Vector.Insts.CoreCloneClone.clone v = ok v := rfl
theorem sends (h : QuorumFits c t) (e : Stands t n kept fl f) {p} (hp : At t p j) : fl.sends c p ⦃ r => r = decide (j ∈ f.senders t) ⦄ :=
  spec_mono (field_sends_spec h.is (small h) p) fun r u => by rw [u, ← e.is.1, decide_eq_decide, side h hp]
theorem tags_in (h : QuorumFits c t) (e : Stands t n kept fl f) {p} (hp : At t p j) : fl.tags_in c p ⦃ r =>
    r.val = if j ∈ f.senders t ∧ tagged f then 32 * (f.targets t j).length else 0 ⦄ := by
  have big := wide h.wide
  have v := e.is.2.2
  have n128 := few h
  refine spec_mono (field_tags_in_spec h.is (small h) (by rw [parties h]; omega) p) fun r u => ?_
  obtain ⟨w, rfl⟩ := party h hp
  rw [u, others_targets h.batch.1 _ w, route_eq]
  simp only [side h hp, e.is.1]
  cases f
  case packed => simp only [routeOf, v.1]; split_ifs <;> simp_all [tagged]
  all_goals (first | exact e.formal.elim | simp only [routeOf, v.1, if_true]) <;> first
    | exact e.formal.elim
    | (simp only [tagged, Field.targets, v.2.2.2.2.1]; simp; done)
    | (simp only [tagged, Field.targets, targetParties_zero v.2.2.2.2.2.2, v.2.2.2.2.1]; simp; done)
    | (cases kept <;> simp [tagged])
theorem entry_of (h : QuorumFits c t) (z : t.slots = 0) {p} (hp : At t p j) :
    fl.entry_of c p ⦃ r => r.val = if j ∈ t.dealers then fl.entry.val else fl.other_entry.val ⦄ := by
  obtain ⟨u, rfl⟩ := party h hp
  exact spec_mono (field_entry_of_dealers h.is (small h) (.inl z) p) fun r e => by simp only [e, dealersEnd_parties h.batch.1 u]
theorem deals (h : QuorumFits c t) {b} (e : Stands t n kept fl (.deal b)) {p p'} (hp : At t p i) (hp' : At t p' j) :
    fl.deals c p p' ⦃ r => r = decide (j ∈ (Field.deal b).targets t i ∧ i ∈ t.dealers) ⦄ := by
  obtain ⟨u, rfl⟩ := party h hp
  obtain ⟨u', rfl⟩ := party h hp'
  rw [wire.Field.deals, show fl.to = dealSide t b from e.is.2.2.2.2.2]
  refine spec_mono (quorum_deals_spec h.ok h.batch.1 h.is (small h) b p p' u) fun r a => ?_
  rw [a, decide_eq_decide, deals_unseeded h.ok h.batch.1 b u u', Field.targets, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun x => ⟨⟨x.2.1, x⟩, x.1⟩, fun x => x.1.2⟩
theorem symbols (h : QuorumFits c t) {w x} (e : Stands t n kept fl (.batched w x)) : fl.symbols c ⦃ v => VecIs v (x.1, t.groups x.2) ⦄ :=
  field_symbols_spec h.is (small h) e.is
end Out
end Refine.MoulinMajorityFull.Coordinator
