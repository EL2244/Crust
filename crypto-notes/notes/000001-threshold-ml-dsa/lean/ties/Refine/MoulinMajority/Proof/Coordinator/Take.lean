import Refine.MoulinMajority.Proof.Coordinator.Relay
import Refine.MoulinMajority.Proof.Oracles
import Refine.MoulinMajority.Statement.Coordinator
open Common Refine.Moulin.Plan MoulinMajority.ByteBlame
/-! # The messages of a round -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : MoulinMajority.Setup} (X : Tables) {l : MoulinMajority.Link G} {t : MoulinMajority.Task G} {w : Words G} {ms : Messages} {g : group.Group} {S : List (MoulinMajority.Party G)} {j : MoulinMajority.Party G}

theorem parties_olds (h : t.receivers = ∅) : partyList t = t.partyList := by simp [partyList, MoulinMajority.Task.receiverList, h]
theorem committee_at {ρ k : ℕ} {at' : ℕ → MoulinMajority.Party G} (R : Committee G ρ #(G.members ρ) k at') (hj : j ∈ G.members ρ) :
    G.point j ∈ Icc 1 #(G.members ρ) ∧ at' (G.point j) = j := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 (R.on ▸ hj)
  rw [R.point s hs]; exact ⟨hs, rfl⟩
theorem parties_of {ρ k : ℕ} {at' : ℕ → MoulinMajority.Party G} (R : Committee G ρ #(G.members ρ) k at') {S : List U8} {ls : List (MoulinMajority.Party G)}
    (e : nats S = ls.map G.point) (h : ∀ j ∈ ls, j ∈ G.members ρ) : ls = Plan.partiesOf at' S ∧ Indexed #(G.members ρ) S := by
  constructor
  · rw [Plan.partiesOf, show (S.map fun s => at' s.val) = (nats S).map at' by simp [nats], e, List.map_map]
    exact (List.map_id' ls).symm.trans (List.map_congr_left fun j hj => (committee_at R (h j hj)).2.symm)
  · intro s hs
    obtain ⟨j, hj, ej⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := (·.val)) hs : s.val ∈ ls.map G.point)
    exact ej ▸ mem_Icc.1 (committee_at R (h j hj)).1
/-- The findings f are y for each way to name the parties of the committee by their indices. -/
def Tells (t : MoulinMajority.Task G) (f : select.Findings) (y : MoulinMajority.Finding G) : Prop :=
  ∀ at', Committee G t.committee #(G.members t.committee) (G.threshold t.committee) at' → FindingsAre at' t f y
/-- The parties that a complaint may name lie in the committee, and the bytes of set are their indices. -/
structure SetIs (set : Slice U8) (t : MoulinMajority.Task G) (S : List (MoulinMajority.Party G)) : Prop where
  (nums : nats set.val = S.map G.point) (home : ∀ j ∈ S, j ∈ G.members t.committee) (nodup : S.Nodup) (ne : S ≠ []) (plain : t.receivers = ∅)
theorem heard_eq (ms : Messages) (p : Usize) : coordinator.heard ms p ⦃ r =>
    bytes r.1.val = ((ms.val[p.val]?).join.map (bytes ·.val)).getD [] ∧ r.2 = ((ms.val[p.val]?).join.map (bytes ·.val)).isSome ⦄ := by
  unfold coordinator.heard
  dsimp only
  split
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using h)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rename_i h
    have h' : p.val < ms.val.length := by simpa using h
    step as ⟨o, eo⟩
    rw [List.getElem?_eq_getElem h', ← eo]
    cases o
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    · simp only [vec_clone, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem heard_spec (h : Hears t ms w) (hj : j ∈ partyList t) {p : Usize} (e : p.val = placeOf t j) :
    coordinator.heard ms p ⦃ r => bytes r.1.val = (w j).getD [] ∧ r.2 = (w j).isSome ⦄ := by
  rw [h j hj, show (t.partyList ++ t.receiverList).idxOf j = p.val from e.symm]; exact heard_eq ms p
theorem heard_any (ms : Messages) (p : Usize) : coordinator.heard ms p ⦃ _ => True ⦄ := spec_mono (heard_eq ms p) fun _ _ => trivial
theorem lists_eq (l : Slice U8) (s : U8) : decode.lists l s ⦃ r => r = decide (s ∈ l.val) ⦄ := by
  unfold decode.lists decode.lists_loop
  refine span_scan stepsSize _ (fun k => s ∉ l.val.take k) _ 0#usize l.len (by simp) ?_ ?_
  · intro k it it' _ hk ek h
    have hk' : k.val < l.val.length := by simpa using hk
    simp only [decode.lists_loop.body, ek, bind_tc_ok]
    step as ⟨a, ea⟩
    split
    · exact (spec_ok _).2 (by simp [← ‹a = s›, ea])
    · exact (spec_ok _).2 (.inl ⟨rfl, by rw [mem_take_succ hk', ← ea]; exact fun x => x.elim h fun y => ‹¬ _› y.symm⟩)
  · intro it it' ek h
    simp only [decode.lists_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem blames_eq (set : Slice U8) (own : U8) (y : Slice U8) :
    coordinator.blames set own y ⦃ r => r = true ↔ ∃ b, y.val = [b] ∧ b ≠ own ∧ b ∈ set.val ⦄ := by
  unfold coordinator.blames
  dsimp only
  split
  · rename_i h
    obtain ⟨b, eb⟩ := List.length_eq_one_iff.1 (show y.val.length = 1 by simpa using congrArg UScalar.val h)
    step as ⟨a, ea⟩
    have ea : a = b := by simp [ea, eb]
    split
    · step as ⟨a', ea'⟩
      have ea' : a' = b := by simp [ea', eb]
      refine spec_mono (lists_eq set a') fun r er => ?_
      simp_all
    · exact (spec_ok _).2 (by simp_all)
  · rename_i h
    exact (spec_ok _).2 ⟨nofun, fun ⟨b, e, _⟩ => absurd (UScalar.eq_of_val_eq (by simp [e])) h⟩
theorem le_point (s : G.Ok) (i : MoulinMajority.Party G) {b : U8} : [byte b] = MoulinMajority.le 1 (G.point i) ↔ b.val = G.point i := by
  have := (s.1 i).2
  simp only [MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true, Fin.ext_iff, byte_val, Fin.val_ofNat]
  omega
/-- A message that blames names one other party of the set. -/
theorem blamed_iff (s : Sound l.task) {set : Slice U8} (hs : SetIs set l.task S) (y : List U8) {i} :
    complainedOf l j (bytes y) S = some i ↔ i ∈ S ∧ i ≠ j ∧ ∃ b, y = [b] ∧ b.val = G.point i := by
  have num (i) : l.task.number i = G.point i := by simp [MoulinMajority.Task.number, hs.plain]
  have inj {a b} (ha : a ∈ S) (hb : b ∈ S) (x : G.point a = G.point b) : a = b := (s.setup.2 _).1.injOn (hs.home a ha) (hs.home b hb) x
  have one {i} : bytes y = MoulinMajority.le 1 (G.point i) ↔ ∃ b, y = [b] ∧ b.val = G.point i := by
    constructor
    · intro x
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (show y.length = 1 by simpa [MoulinMajority.le] using congrArg List.length x)
      exact ⟨b, rfl, (le_point s.setup i).1 x⟩
    · rintro ⟨b, rfl, x⟩; exact (le_point s.setup i).2 x
  unfold complainedOf
  simp only [num]
  constructor
  · intro x
    have a := List.mem_of_find?_eq_some x
    rw [hs.nodup.mem_erase_iff] at a
    exact ⟨a.2, a.1, one.1 (by simpa using List.find?_some x)⟩
  · rintro ⟨a, b, c⟩
    obtain ⟨i', x⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, hs.nodup.mem_erase_iff.2 ⟨b, a⟩, by simpa using one.2 c⟩ :
      ((S.erase j).find? fun i => bytes y = MoulinMajority.le 1 (G.point i)).isSome)
    obtain ⟨b1, e1, e2⟩ := one.1 (by simpa using List.find?_some x)
    obtain ⟨b2, e3, e4⟩ := c
    rw [x, inj (List.mem_of_mem_erase (List.mem_of_find?_eq_some x)) a (by rw [← e2, ← e4]; simp_all)]
theorem blames_spec {set : Slice U8} (s : Sound l.task) (hs : SetIs set l.task S) (hj : j ∈ l.task.partyList) {own : U8} (e : own.val = G.point j) (y : Slice U8) :
    coordinator.blames set own y ⦃ r => r = (complainedOf l j (bytes y.val) S).isSome ⦄ := by
  refine spec_mono (blames_eq set own y) fun r hr => Bool.eq_iff_iff.2 (hr.trans ?_)
  rw [Option.isSome_iff_exists]
  simp only [blamed_iff s hs]
  constructor
  · rintro ⟨b, e1, e2, e3⟩
    obtain ⟨i, hi, ei⟩ := List.mem_map.1 (hs.nums ▸ List.mem_map_of_mem (f := (·.val)) e3 : b.val ∈ S.map G.point)
    exact ⟨i, hi, fun x => e2 (UScalar.eq_of_val_eq (by rw [e, ← x, ei])), b, e1, ei.symm⟩
  · rintro ⟨i, hi, ne, b, e1, e2⟩
    obtain ⟨b', hb, eb⟩ := List.mem_map.1 (hs.nums.symm ▸ List.mem_map_of_mem (f := G.point) hi : G.point i ∈ nats set.val)
    refine ⟨b, e1, fun x => ne ((s.setup.2 _).1.injOn (hs.home i hi) (s.task.1 (mem_olds.1 hj)) (by rw [← e2, x, e])), ?_⟩
    rwa [show b = b' from UScalar.eq_of_val_eq (e2.trans eb.symm)]
/-- The set of a batch, or no set. -/
def MaySet (set : Slice U8) (t : MoulinMajority.Task G) (S : List (MoulinMajority.Party G)) : Prop := SetIs set t S ∨ set.val = [] ∧ S = []
def pairNums (v : List (U8 × U8)) : List (ℕ × ℕ) := v.map fun p => (p.1.val, p.2.val)
def disputeOf (l : MoulinMajority.Link G) (S : List (MoulinMajority.Party G)) (j : MoulinMajority.Party G) (d : Bytes) : Option (ℕ × ℕ) := (complainedOf l j d S).map fun i => (G.point j, G.point i)
theorem complaint_spec {set : Slice U8} (s : Sound l.task) (hs : MaySet set l.task S) (hj : j ∈ partyList l.task) {own : U8} (e : own.val = G.point j)
    (y : Slice U8) (f : select.Findings) (hf : f.disputes.val.length ≤ 256) : coordinator.complaint set own y f ⦃ r =>
      r.1 = (complainedOf l j (bytes y.val) S).isSome ∧ r.2 = { f with disputes := r.2.disputes } ∧
        pairNums r.2.disputes.val = pairNums f.disputes.val ++ (disputeOf l S j (bytes y.val)).toList ⦄ := by
  have hw := s.max
  unfold coordinator.complaint
  rcases hs with hs | ⟨h1, rfl⟩
  · have hj' := parties_olds hs.plain ▸ hj
    refine spec_bind (blames_spec s hs hj' e y) fun b eb => ?_
    cases x : complainedOf l j (bytes y.val) S with
    | none => simp only [eb, x, Option.isSome_none, Bool.false_eq_true, if_false]; exact (spec_ok _).2 ⟨rfl, rfl, by simp [disputeOf, x]⟩
    | some i =>
      obtain ⟨-, -, b', e1, e2⟩ := (blamed_iff s hs _).1 x
      simp only [eb, x, Option.isSome_some, if_true]
      have : 0 < y.val.length := by simp [e1]
      step as ⟨a, ea⟩
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨rfl, rfl, ?_⟩
      rw [disputeOf, x]; simp [ev, pairNums, ea, e1, e, e2]
  · refine spec_bind (blames_eq set own y) fun b eb => ?_
    have : b = false := by cases b <;> simp_all
    simp only [this, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨rfl, rfl, by simp [disputeOf, complainedOf]⟩
theorem findings_default : select.Findings.Insts.CoreDefaultDefault.default =
    .ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, none⟩ := by
  simp only [select.Findings.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_tc_ok]
/-- Findings with no misfit, from their lists of indices. -/
theorem tells_lists (hg : GroupIs g l.task) {set} (hs : SetIs set l.task S) {f : select.Findings} {names silent : List (MoulinMajority.Party G)} {d : MoulinMajority.Party G → Option Bytes}
    (h1 : nats f.cheaters.val = names.map G.point) (h1' : names ⊆ l.task.partyList) (h2 : nats f.silent.val = silent.map G.point) (h2' : silent.Sublist l.task.partyList)
    (h3 : pairNums f.disputes.val = l.task.partyList.filterMap fun j => (d j).bind (disputeOf l S j)) (h4 : f.misfit = none) :
    Tells l.task f { blamed := names, silent := silent, disputes := l.task.partyList.filterMap fun j => ((d j).bind (complainedOf l j · S)).map ({j, ·}) } := by
  intro at' R
  have home : ∀ j ∈ l.task.partyList, j ∈ G.members l.task.committee := fun _ a => hg.sound.task.1 (mem_olds.1 a)
  have a2 := parties_of R h2 fun j a => home j (h2'.subset a)
  have key {j i d'} (hj : j ∈ l.task.partyList) (x : complainedOf l j d' S = some i) : i ∈ G.members l.task.committee ∧ i ≠ j := by
    have a := List.mem_of_find?_eq_some x
    rw [hs.nodup.mem_erase_iff] at a
    exact ⟨hs.home i a.2, a.1⟩
  refine ⟨_, hg.old, parties_of R h1 fun j a => home j (h1' a), ⟨?_, fun p hp => ?_⟩, ⟨a2.1, a2.2, ?_⟩, by rw [h4]; trivial⟩
  · rw [Plan.pairsOf, show (f.disputes.val.map fun p => ({at' p.1.val, at' p.2.val} : Finset _)) =
      (pairNums f.disputes.val).map fun p => {at' p.1, at' p.2} by simp [pairNums], h3, List.map_filterMap]
    refine List.filterMap_congr fun j hj => ?_
    cases d j with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, disputeOf, Option.map_map]
      cases x : complainedOf l j y S with
      | none => rfl
      | some i => simp [(committee_at R (home j hj)).2, (committee_at R (key hj x).1).2]
  · have hp' : (p.1.val, p.2.val) ∈ pairNums f.disputes.val := List.mem_map_of_mem (f := fun p : U8 × U8 => (p.1.val, p.2.val)) hp
    rw [h3] at hp'
    obtain ⟨j, hj, x⟩ := List.mem_filterMap.1 hp'
    obtain ⟨y, -, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨i, xi, x⟩ := Option.map_eq_some_iff.1 x
    obtain ⟨e1, e2⟩ : G.point j = p.1.val ∧ G.point i = p.2.val := Prod.mk.inj x
    refine ⟨e1 ▸ (committee_at R (home j hj)).1, e2 ▸ (committee_at R (key hj xi).1).1, fun q => (key hj xi).2 ?_⟩
    exact (hg.sound.setup.2 _).1.injOn (key hj xi).1 (home j hj) (by rw [e1, e2, q])
  · refine List.Nodup.of_map (fun x : U8 => x.val) (?_ : (nats f.silent.val).Nodup)
    rw [h2]
    exact ((sort_nodup _ _).sublist h2').map_on fun a ha b hb => (hg.sound.setup.2 _).1.injOn (home a (h2'.subset ha)) (home b (h2'.subset hb))
theorem filterMap_one {α β : Type} (φ : α → Option β) (a : α) : [a].filterMap φ = (φ a).toList := by
  rw [List.filterMap_cons]; split <;> simp_all
theorem pairNums_length (v : List (U8 × U8)) : (pairNums v).length = v.length := List.length_map _
theorem blamed_nil (l : MoulinMajority.Link G) (j S) : complainedOf l j [] S = none := List.find?_eq_none.2 fun _ _ => by simp [MoulinMajority.le]
theorem dispute_getD (d : Option Bytes) : disputeOf l S j (d.getD []) = d.bind (disputeOf l S j) := by
  cases d <;> simp [disputeOf, blamed_nil]
/-- The complaints among the messages. -/
theorem complaints_spec {set : Slice U8} (hg : GroupIs g l.task) (hs : SetIs set l.task S) (h : Hears l.task ms w) :
    coordinator.complaints g set ms ⦃ f => Tells l.task f { disputes := (sortMessages l w (fun _ _ => True) S).disputes } ∧
      f.cheaters.val = [] ∧ f.silent.val = [] ∧ f.misfit = none ∧ f.disputes.val.length ≤ 128 ∧
      pairNums f.disputes.val = l.task.partyList.filterMap fun j => (w j).bind (disputeOf l S j) ⦄ := by
  have so := parties_olds hs.plain
  have sz := hg.sound.olds_le
  unfold coordinator.complaints coordinator.complaints_loop
  rw [findings_default, bind_tc_ok]
  refine spec_bind hg.size_spec fun n en => ?_
  refine index_loop _ (fun k (f : select.Findings) => f.cheaters.val = [] ∧ f.silent.val = [] ∧ f.misfit = none ∧
    pairNums f.disputes.val = (l.task.partyList.take k).filterMap fun j => (w j).bind (disputeOf l S j)) _ 0#usize n _ (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
  · intro k it it' f hk ek ⟨h1, h2, h3, h4⟩
    have hk' : k.val < (partyList l.task).length := en ▸ hk
    have hj := List.getElem_mem hk'
    have ek' := (hg.sound.placeOf_at hk').symm
    simp only [coordinator.complaints_loop.body, ek, bind_tc_ok]
    refine spec_bind (hg.point_party hj ek') fun o eo => ?_
    refine spec_bind (heard_spec h hj ek') fun ⟨v, _⟩ ⟨ev, _⟩ => ?_
    rw [uncurry_apply_pair]
    refine spec_bind (complaint_spec hg.sound (.inl hs) hj eo v.deref f ?_) fun ⟨b, f1⟩ ⟨_, e1, e2⟩ => ?_
    · rw [← pairNums_length, h4]; exact (List.length_filterMap_le ..).trans (by simp; omega)
    dsimp only at ev e1 e2
    refine (spec_ok _).2 ⟨_, rfl, by rw [e1]; exact h1, by rw [e1]; exact h2, by rw [e1]; exact h3, ?_⟩
    rw [e2, h4, deref_val, ev, dispute_getD, ← so, List.take_succ_eq_append_getElem hk', List.filterMap_append, filterMap_one]
  · intro it it' f ek ⟨h1, h2, h3, h4⟩
    simp only [coordinator.complaints_loop.body, ek, bind_tc_ok]
    rw [en, so, List.take_length] at h4
    refine (spec_ok _).2 ⟨_, rfl, tells_lists hg hs (names := []) (silent := []) (by simp [h1, nats]) (by simp) (by simp [h2, nats]) (by simp) h4 h3, h1, h2, h3, ?_, h4⟩
    rw [← pairNums_length, h4]; exact (List.length_filterMap_le ..).trans sz
/-- How take sorts the message of party j. -/
def Silent (l : MoulinMajority.Link G) (w : Words G) (S : List (MoulinMajority.Party G)) (j : MoulinMajority.Party G) : Prop := (S ≠ [] ∨ ∃ f ∈ l.fields, j ∈ f.senders l.task) ∧ w j = none
def Heard (l : MoulinMajority.Link G) (w : Words G) (S : List (MoulinMajority.Party G)) (j : MoulinMajority.Party G) : Prop := ¬ Silent l w S j ∧ complainedOf l j ((w j).getD []) S = none
theorem sends_spec {fields : Slice wire.Field} (hf : FieldsAre l fields.val) (hj : j ∈ partyList l.task) {p : Usize} (e : p.val = placeOf l.task j) (b : Bool) :
    coordinator.take_loop0_loop0 ⟨0#usize, fields.len⟩ fields p b ⦃ r => r = true ↔ b = true ∨ ∃ f ∈ l.fields, j ∈ f.senders l.task ⦄ := by
  unfold coordinator.take_loop0_loop0
  refine index_loop _ (fun k (r : Bool) => r = true ↔ b = true ∨ ∃ f ∈ l.fields.take k, j ∈ f.senders l.task) _ 0#usize fields.len _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk ek hr
    have hk' : k.val < l.fields.length := by simpa [← hf.length_eq] using hk
    obtain ⟨q, hc⟩ := forall₂_at hf (List.getElem?_eq_getElem hk')
    simp only [coordinator.take_loop0_loop0.body, ek, bind_tc_ok, mem_take_succ hk', or_and_right, exists_or, exists_eq_left, ← or_assoc, ← hr]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    · step as ⟨c, ec⟩
      refine spec_bind (has_spec _ p) fun r1 e1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [e1, deref_val, ec, hc.senders, e, placeOf_mem hj]; simp_all
  · intro it it' r ek hr
    simp only [coordinator.take_loop0_loop0.body, ek, bind_tc_ok]
    rw [show fields.len.val = l.fields.length by simpa using hf.length_eq, List.take_length] at hr
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
/-- What take holds after the parties L. -/
structure Sorted (l : MoulinMajority.Link G) (w : Words G) (S L : List (MoulinMajority.Party G)) (f : select.Findings) (cuts : List wire.Cut) : Prop where
  silent : nats f.silent.val = (L.filter (Silent l w S ·)).map G.point
  pairs : pairNums f.disputes.val = L.filterMap fun j => (w j).bind (disputeOf l S j)
  names : nats f.cheaters.val = (L.filter fun j => Heard l w S j ∧ partsK l j ((w j).getD []) = none).map G.point
  misfit : f.misfit = none
  cuts : List.Forall₂ (fun c j => MsgIs l j c ((partsK l j ((w j).getD [])).getD [])) cuts
    (L.filter fun j => Heard l w S j ∧ partsK l j ((w j).getD []) ≠ none)
theorem take_loop (ok : RoundOk l) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) (hg : GroupIs g l.task) {set : Slice U8}
    (hs : MaySet set l.task S) (h : Hears l.task ms w) : coordinator.take fields g set ms ⦃ r => ∃ f cuts, Sorted l w S (partyList l.task) f cuts.val ∧
      r = if cuts.val.length = (partyList l.task).length then .Ok cuts else .Err (.Found f) ⦄ := by
  have hw := ok.sound.max
  have sz := ok.sound.size_le
  have em : set.val = [] ↔ S = [] := by
    rcases hs with hs | hs
    · exact ⟨fun x => by simpa [x, nats] using hs.nums.symm, fun x => absurd x hs.ne⟩
    · simp [hs.1, hs.2]
  unfold coordinator.take coordinator.take_loop0
  rw [findings_default, bind_tc_ok]
  refine spec_bind hg.size_spec fun n en => ?_
  refine spec_bind (index_loop _ (fun k (s : select.Findings × alloc.vec.Vec wire.Cut) => Sorted l w S ((partyList l.task).take k) s.1 s.2.val)
    (fun s => Sorted l w S (partyList l.task) s.1 s.2.val) 0#usize n _ (by simp) ⟨rfl, rfl, rfl, rfl, .nil⟩ ?_ ?_) fun ⟨f, cuts⟩ hs' => ?_
  · rintro k it it' ⟨f, cuts⟩ hk ek hs'
    dsimp only at hs'
    have hk' : k.val < (partyList l.task).length := en ▸ hk
    have hj := List.getElem_mem hk'
    have ek' := (ok.sound.placeOf_at hk').symm
    rw [List.take_succ_eq_append_getElem hk']
    have tk : ((partyList l.task).take k.val).length ≤ 256 := by simp; omega
    generalize (partyList l.task)[k.val] = j at hj ek'
    generalize (partyList l.task).take k.val = L at hs' tk
    have l1 : f.silent.val.length ≤ 256 := by rw [← nats_length, hs'.silent, List.length_map]; exact (List.length_filter_le ..).trans tk
    have l2 : f.disputes.val.length ≤ 256 := by rw [← pairNums_length, hs'.pairs]; exact (List.length_filterMap_le ..).trans tk
    have l3 : f.cheaters.val.length ≤ 256 := by rw [← nats_length, hs'.names, List.length_map]; exact (List.length_filter_le ..).trans tk
    have l4 : cuts.val.length ≤ 256 := by rw [hs'.cuts.length_eq]; exact (List.length_filter_le ..).trans tk
    simp only [coordinator.take_loop0.body, ek, bind_tc_ok]
    refine spec_bind (heard_spec h hj ek') fun ⟨v, came⟩ ⟨ev, ec⟩ => ?_
    dsimp only at ev ec
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    refine spec_bind (sends_spec hf hj ek' _) fun sends es => ?_
    have es : sends = true ↔ S ≠ [] ∨ ∃ f ∈ l.fields, j ∈ f.senders l.task := by rw [es, ne_eq, ← em]; simp
    have loud (ns : ¬ Silent l w S j) : (do
        let i1 ← group.Group.point g k
        let (b1, found1) ← coordinator.complaint set i1 v.deref f
        if b1 then Result.ok (cont (it', found1, cuts)) else do
          let o1 ← wire.Cut.message fields k v.deref
          match o1 with
          | none => do
            let i2 ← group.Group.point g k
            let v ← alloc.vec.Vec.push found1.cheaters i2
            Result.ok (cont (it', { found1 with cheaters := v }, cuts))
          | some cut => do
            let cuts1 ← alloc.vec.Vec.push cuts cut
            Result.ok (cont (it', found1, cuts1)) : Result (ControlFlow _ (select.Findings × alloc.vec.Vec wire.Cut))) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ Sorted l w S (L ++ [j]) s'.1 s'.2.val ⦄ := by
      refine spec_bind (hg.point_party hj ek') fun o eo => ?_
      refine spec_bind (complaint_spec ok.sound hs hj eo v.deref f l2) fun ⟨b, f1⟩ ⟨e0, e1, e2⟩ => ?_
      dsimp only at e0 e1 e2
      rw [deref_val, ev] at e0 e2
      have p1 : pairNums f1.disputes.val = (L ++ [j]).filterMap fun j => (w j).bind (disputeOf l S j) := by
        rw [e2, hs'.pairs, dispute_getD, List.filterMap_append, filterMap_one]
      have s1 : nats f1.silent.val = ((L ++ [j]).filter (Silent l w S ·)).map G.point := by rw [e1]; simp [hs'.silent, ns]
      have m1 : f1.misfit = none := by rw [e1]; exact hs'.misfit
      have c1 : f1.cheaters = f.cheaters := by rw [e1]
      rw [uncurry_apply_pair]
      split
      · have nh : ¬ Heard l w S j := fun x => by rename_i hb; rw [e0, x.2] at hb; cases hb
        exact (spec_ok _).2 ⟨_, rfl, s1, p1, by simp [c1, hs'.names, nh], m1, by simpa [nh] using hs'.cuts⟩
      have hh : Heard l w S j := ⟨ns, by rename_i hb; rw [e0] at hb; simpa using hb⟩
      refine spec_bind (message_spec ok hf hj ek' v.deref) fun o1 e3 => ?_
      rw [deref_val, ev] at e3
      cases x : partsK l j ((w j).getD []) with
      | none =>
        simp only [x] at e3; subst e3
        refine spec_bind (hg.point_party hj ek') fun o2 eo2 => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [c1]; omega)) fun v2 ev2 => (spec_ok _).2 ⟨_, rfl, s1, p1, ?_, m1, ?_⟩
        · rw [List.filter_append, List.filter_cons_of_pos (by simp [hh, x]), List.map_append, ← hs'.names]; simp [ev2, c1, nats, eo2]
        · simpa [x] using hs'.cuts
      | some p =>
        simp only [x] at e3
        obtain ⟨c, rfl, hc⟩ := e3
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 ev2 => (spec_ok _).2 ⟨_, rfl, s1, p1, by simp [c1, hs'.names, x], m1, ?_⟩
        rw [ev2, List.filter_append, List.filter_cons_of_pos (by simp [hh, x])]
        exact List.rel_append hs'.cuts (.cons (by simpa [x] using hc) .nil)
    split
    · split
      · exact loud fun x => by simp_all [x.2]
      · have si : Silent l w S j := ⟨es.1 ‹_›, by simp_all⟩
        have nh : ¬ Heard l w S j := fun x => x.1 si
        refine spec_bind (hg.point_party hj ek') fun o eo => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 ev2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, hs'.misfit, ?_⟩
        · simp [ev2, si, nats, ← eo]; exact hs'.silent
        · simp [hs'.pairs, si.2]
        · simp [hs'.names, nh]
        · simpa [nh] using hs'.cuts
    · exact loud fun x => ‹¬ _› (es.2 x.1)
  · rintro it it' ⟨f, cuts⟩ ek hs'
    simp only [coordinator.take_loop0.body, ek, bind_tc_ok]
    rw [en, List.take_length] at hs'
    exact (spec_ok _).2 ⟨_, rfl, hs'⟩
  · rw [uncurry_apply_pair]
    refine spec_bind hg.size_spec fun n' en' => ?_
    split
    · exact (spec_ok _).2 ⟨f, cuts, hs', (if_pos (by rw [← en', ← ‹_ = n'›]; simp)).symm⟩
    · exact (spec_ok _).2 ⟨f, cuts, hs', (if_neg fun x => ‹¬ _› (UScalar.eq_of_val_eq (by simp [x, en']))).symm⟩
theorem Sorted.all {f cuts} (h : Sorted l w S (partyList l.task) f cuts) : cuts.length = (partyList l.task).length ↔
    ∀ j ∈ partyList l.task, Heard l w S j ∧ partsK l j ((w j).getD []) ≠ none := by
  rw [h.cuts.length_eq, List.length_filter_eq_length_iff]; simp
theorem Sorted.cutsAre {f cuts} (h : Sorted l w S (partyList l.task) f cuts) (e : cuts.length = (partyList l.task).length) :
    CutsAre l cuts fun j => (partsK l j ((w j).getD [])).getD [] := by
  have := h.cuts
  rwa [List.filter_eq_self.2 fun j hj => by simpa using h.all.1 e j hj] at this
/-- The messages of a round of a batch or of an online phase. -/
theorem take_spec (ok : RoundOk l) (hc : ∀ s t, MoulinMajority.Field.ciphertexts s t ∉ l.fields) {fields : Slice wire.Field} (hf : FieldsAre l fields.val)
    (hg : GroupIs g l.task) {set : Slice U8} (hs : SetIs set l.task S) (h : Hears l.task ms w) :
    coordinator.take fields g set ms ⦃ r => if (formal l w S).Nonempty then ∃ f, r = .Err (.Found f) ∧ Tells l.task f (formal l w S)
      else ∃ cuts, r = .Ok cuts ∧ CutsAre l cuts.val (cutAll l w) ⦄ := by
  refine spec_mono (take_loop ok hf hg (.inl hs) h) fun r ⟨f, cuts, hs', er⟩ => ?_
  have so := parties_olds hs.plain
  have si (j) : Silent l w S j ↔ w j = none := by simp [Silent, hs.ne]
  have pk (j) := partsK_eq (j := j) hc
  have iff : (formal l w S).Nonempty ↔ ¬ cuts.val.length = (partyList l.task).length := by
    rw [hs'.all, so]
    simp only [formal, sortMessages, MoulinMajority.Finding.Nonempty, Heard, si, pk, ne_eq, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, Option.isSome_none,
      Bool.false_eq_true, or_false, ← not_and_or, not_iff_not, ← forall₂_and]
    refine forall₂_congr fun j _ => ?_
    cases w j <;> simp [Option.isSome_iff_ne_none]
    tauto
  split
  · refine ⟨f, by rw [er, if_neg (iff.1 ‹_›)], tells_lists hg hs ?_ (List.filter_subset_self _) ?_ List.filter_sublist (so ▸ hs'.pairs) hs'.misfit⟩
    · rw [hs'.names, so]
      refine congrArg _ (List.filter_congr fun j _ => ?_)
      cases x : w j <;> simp [Heard, si, pk, x]
    · rw [hs'.silent, so]; simp only [si]
  · have e := not_not.1 (mt iff.2 ‹_›)
    refine ⟨cuts, by rw [er, if_pos e], (hs'.cutsAre e).congr fun j hj => ?_⟩
    have := (hs'.all.1 e j hj).1.1
    rw [si] at this
    obtain ⟨d, ed⟩ := Option.ne_none_iff_exists'.1 this
    simp [cutAll, ed, pk]
/-- The messages of a round of key generation or resharing. -/
theorem take_keying (ok : RoundOk l) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) (hg : GroupIs g l.task) {set : Slice U8}
    (hs : set.val = []) (h : Hears l.task ms w) : coordinator.take fields g set ms ⦃ r =>
      if ∃ j ∈ l.task.partyList ++ l.task.receiverList, w j = none ∧ (∃ f ∈ l.fields, j ∈ f.senders l.task) ∨ partsK l j ((w j).getD []) = none then ∃ e, r = .Err e
      else ∃ cuts, r = .Ok cuts ∧ CutsAre l cuts.val fun j => (partsK l j ((w j).getD [])).getD [] ⦄ := by
  refine spec_mono (take_loop ok hf hg (S := []) (.inr ⟨hs, rfl⟩) h) fun r ⟨f, cuts, hs', er⟩ => ?_
  have iff : (∃ j ∈ l.task.partyList ++ l.task.receiverList, w j = none ∧ (∃ f ∈ l.fields, j ∈ f.senders l.task) ∨ partsK l j ((w j).getD []) = none) ↔
      ¬ cuts.val.length = (partyList l.task).length := by
    rw [hs'.all]
    simp only [not_forall, exists_prop]
    refine exists_congr fun j => and_congr Iff.rfl ?_
    simp only [Heard, Silent, complainedOf, ne_eq, not_true, false_or, List.erase_nil, List.find?_nil, and_true]
    rw [and_comm, not_and_or, not_not, not_not]
  split
  · exact ⟨_, by rw [er, if_neg (iff.1 ‹_›)]⟩
  · have e := not_not.1 (mt iff.2 ‹_›)
    exact ⟨cuts, by rw [er, if_pos e], hs'.cutsAre e⟩
theorem whole_le (p : MoulinMajority.ByteBlame.Parts G) (n : ℕ) : (entryOf p n).length ≤ (whole p).length := by
  rw [← halves_flatten, ← (halves_at p n).1, List.getD_eq_getElem?_getD]
  cases e : (halves p)[2 * n]? with
  | none => simp
  | some y => exact (List.sublist_flatten_of_mem (List.mem_of_getElem? e)).length_le
/-- The digest of a message without its tags. -/
theorem digest_spec (ok : RoundOk l) {c : wire.Cut} {p : MoulinMajority.ByteBlame.Parts G} (h : MsgIs l j c p) {n : Usize} (e : n.val = l.fields.length) :
    coordinator.digest (X := X.ext) c n ⦃ r => bytes r.val = List.ofFn (digestOf X (untagged p)) ⦄ := by
  have hw := ok.sound.max
  have few := ok.few
  have big (k) (hk : k < l.fields.length) : (entryOf p k).length ≤ 2 ^ 41 := by
    have hm := List.getElem_mem hk
    have a := (h.1.entry_size (List.getElem?_eq_getElem hk)).1
    have := entry_le ok hm j
    omega
  unfold coordinator.digest coordinator.digest_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (List.range k).flatMap (entryOf p) ∧ v.val.length ≤ 2 ^ 41 * k)
    (fun v => bytes v.val = untagged p) 0#usize n _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun v ev => ?_
  · intro k it it' v hk ek ⟨h1, h2⟩
    simp only [coordinator.digest_loop.body, ek, bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (h.entry_spec (e ▸ hk) ea) fun s es => ?_
    have := big _ (e ▸ hk)
    have ls : s.val.length = (entryOf p k.val).length := by rw [← es, bytes_length]
    refine spec_bind (extend_spec v s (by omega)) fun v1 e1 => (spec_ok _).2 ⟨_, rfl, ?_, by rw [e1, List.length_append]; omega⟩
    rw [e1, bytes_append, h1, es, List.range_succ, List.flatMap_append]; simp
  · intro it it' v ek ⟨h1, _⟩
    simp only [coordinator.digest_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, e, untagged_eq h.1]⟩
  · refine spec_mono (X.hash_long_spec (show Labels suite.MESSAGE "message" by unfold suite.MESSAGE; exact names_toStr _ _) _) fun r er => ?_
    rw [er, deref_val, ev]; exact bytes_arr 64#usize _
end Refine.Moulin.Coordinator
