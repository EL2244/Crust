import Refine.ChainDesk.Proof.Lookups
/-! # Fragments in line -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P S : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {z : core.default.Default S}

namespace Lines

/-- The number of a slot and its shards. -/
abbrev slotOf (x : U64 × Option S) : ℕ × Option S := (x.1.val, x.2)
/-- A slot for each name of l that has none. -/
def fill {V : Type} (v : V) (l : List Name) (m : List (Name × V)) : List (Name × V) :=
  l.foldl (fun m n => if (look m n).isSome then m else put m n v) m
theorem fill_spec {V : Type} (v : V) (l : List Name) : ∀ m, Rises m → Rises (fill v l m) ∧
    ∀ k, look (fill v l m) k = (look m k).or (if k ∈ l then some v else none) := by
  induction l with
  | nil => intro m h; exact ⟨h, by simp [fill]⟩
  | cons n l ih =>
    intro m h
    by_cases q : (look m n).isSome
    · have := ih m h
      simp only [fill, List.foldl_cons, q, if_true] at this ⊢
      refine ⟨this.1, fun k => ?_⟩
      rw [this.2]
      by_cases e : k = n
      · subst e; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 q; simp [hx]
      · simp [e]
    · have := ih _ (h.put n v)
      simp only [fill, List.foldl_cons, q, Bool.false_eq_true, if_false] at this ⊢
      refine ⟨this.1, fun k => ?_⟩
      rw [this.2, look_put]
      by_cases e : k = n
      · subst e; simp [Option.not_isSome_iff_eq_none.1 q]
      · simp [e]
theorem fill_congr {V : Type} (v : V) {l l' : List Name} (e : ∀ k, k ∈ l ↔ k ∈ l') {m} (h : Rises m) :
    fill v l m = fill v l' m :=
  rises_ext (fill_spec v l m h).1 (fill_spec v l' m h).1 fun k => by simp [(fill_spec v _ m h).2, e]

/-- The pieces of which fragments are wanted. -/
def coded (w : Wanted P) : List Name := ((w.map fun x => (ofLex x.1).2).filter (·.IsShard)).map (·.piece)

theorem coded_spec (w : BTreeMap (P × RName) (U64 × Usize) Global) : desk.slots.coded w ⦃ m =>
    Rises (read toName id m) ∧ m.items.length ≤ w.items.length ∧
      ∀ k, (look (read toName id m) k).isSome ↔ k ∈ coded (toWanted w) ⦄ := by
  unfold desk.slots.coded desk.slots.coded_loop
  simp only [BTreeMapKVGlobal.new, BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l (m : BTreeMap RName Bool Global) => Rises (read toName id m) ∧
    m.items.length + l.length ≤ w.items.length ∧ ∀ k, (look (read toName id m) k).isSome ∨ k ∈ coded (toWanted ⟨l⟩) ↔
      k ∈ coded (toWanted w)) _ _ _ ⟨by simp [Rises], by simp, by simp⟩ ?_ ?_
  · rintro ⟨⟨p, k, d⟩, x⟩ l m ⟨h1, h2, h3⟩
    have e : coded (toWanted ⟨((p, k, d), x) :: l⟩) =
        (if (toName (k, d)).IsShard then [(toName (k, d)).piece] else []) ++ coded (toWanted (P := P) ⟨l⟩) := by
      simp only [coded, toWanted, ChainStreams.read, List.map_cons, byName, ofLex_toLex, List.filter_cons, decide_eq_true_eq]
      split_ifs <;> rfl
    simp only [desk.slots.coded_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, lift, bne_iff_ne, ← isShard_iff k d]
    simp only [e, List.length_cons] at h2 h3
    split_ifs at h3 ⊢ with q
    · obtain ⟨old, m', e', hm⟩ := insert_eq core.core.clone.CloneGlobal reads_name h1 (k &&& ~~~streams.SHARD, d) true
      have len := length_put_le h1 (toName (k &&& ~~~streams.SHARD, d)) true
      simp only [e', bind_tc_ok, uncurry_apply_pair]
      refine ret ⟨_, rfl, hm ▸ h1.put .., by rw [← id_eq true, ← hm] at len; simp at len; omega, fun n => ?_⟩
      rw [← h3, hm, look_put, piece_toName]
      by_cases a : n = (toName (k, d)).piece <;> simp [a]
    · exact ret ⟨_, rfl, h1, by omega, by simpa using h3⟩
  · rintro m ⟨h1, h2, h3⟩
    simp only [desk.slots.coded_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, h1, by simpa using h2, by simpa [coded, toWanted] using h3⟩

theorem unsought_spec (w : Words64) (s : desk.slots.Slots P S) (hl : s.shards.items.length < 2 ^ 60)
    (m : BTreeMap RName Bool Global) (hm : Rises (read toName id m)) : desk.slots.Slots.unsought c o z s m ⦃ v =>
      v.val.map toName = ((toSlots s).shards.filter fun x => !(look (read toName id m) x.1).isSome).map (·.1) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold desk.slots.Slots.unsought desk.slots.Slots.unsought_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l (v : alloc.vec.Vec RName) => v.val.length + l.length ≤ s.shards.items.length ∧
    v.val.map toName ++ ((read toName slotOf (⟨l⟩ : BTreeMap RName (U64 × Option S) Global)).filter fun x =>
      !(look (read toName id m) x.1).isSome).map (·.1) =
      ((toSlots s).shards.filter fun x => !(look (read toName id m) x.1).isSome).map (·.1)) _ _ _ ⟨by simp, rfl⟩ ?_ ?_
  · rintro ⟨n, x⟩ l v ⟨h1, h2⟩
    simp only [desk.slots.Slots.unsought_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, contains_eq _ _ reads_name hm]
    rw [List.length_cons] at h1
    rw [show read toName slotOf (⟨(n, x) :: l⟩ : BTreeMap RName (U64 × Option S) Global) =
      (toName n, slotOf x) :: read toName slotOf (⟨l⟩ : BTreeMap RName (U64 × Option S) Global) from rfl, List.filter_cons] at h2
    cases q : (look (read toName id m) (toName n)).isSome <;> simp only [q, Bool.false_eq_true, if_false, if_true,
      Bool.not_true, Bool.not_false, List.map_cons] at h2 ⊢
    · step as ⟨v', hv⟩
      exact ⟨_, rfl, by simp [hv]; omega, by rw [← h2, hv]; simp⟩
    · exact ret ⟨_, rfl, by omega, h2⟩
  · rintro v ⟨-, h2⟩
    simp only [desk.slots.Slots.unsought_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by rw [← List.append_nil (v.val.map toName)]; exact h2⟩

theorem seek_spec (w : Words64) {fresh : S} (hz : z.default = ok fresh) (s : desk.slots.Slots P S)
    (h : Rises (toSlots s).shards) (hl : s.shards.items.length < 2 ^ 60) (x : BTreeMap (P × RName) (U64 × Usize) Global)
    (hx : x.items.length < 2 ^ 60) (hm : s.made.val < 2 ^ 63) :
    desk.slots.Slots.seek c o z s x ⦃ r => toSlots r = (toSlots s).seek fresh (toWanted x) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold desk.slots.Slots.seek
  refine spec_bind (coded_spec x) fun m ⟨h1, h2, h3⟩ => ?_
  refine spec_bind (unsought_spec w s hl m h1) fun gone hg => ?_
  refine spec_bind (remove_all_spec reads_name (g := slotOf) h _) fun kept hk => ?_
  have hk : read toName slotOf kept = (toSlots s).shards.filter (·.1 ∈ coded (toWanted x)) := by
    rw [hk, show (alloc.vec.Vec.deref gone).val = gone.val by simp, hg]
    refine (erase_failing h fun y => (look (read toName id m) y.1).isSome).trans (List.filter_congr fun y _ => ?_)
    rw [Bool.eq_iff_iff, h3]; simp
  refine spec_bind (keys_spec _ (fun _ => rfl) m (by omega)) fun names hn => ?_
  have good : Rises (read toName slotOf kept) := hk ▸ h.filter _
  step as ⟨made, hmade⟩
  have inner : desk.slots.Slots.seek_loop z ⟨0#usize, alloc.vec.Vec.len names⟩ kept made names ⦃ r =>
      read toName slotOf r = fill (made.val, some fresh) (names.val.map toName) (read toName slotOf kept) ⦄ := by
    unfold desk.slots.Slots.seek_loop
    refine index_fold _ (read toName slotOf)
      (fun a y => if (look a (toName y.1)).isSome then a else put a (toName y.1) (made.val, some fresh))
      (fun _ r => Rises (read toName slotOf r)) _ names.val _ (by simp) _ good ?_ ?_
    · intro i it it' r hi e hr
      simp only [desk.slots.Slots.seek_loop.body, e, bind_tc_ok]
      step as ⟨n, hn'⟩
      rw [contains_eq _ _ reads_name hr, bind_tc_ok, ← hn']
      split_ifs
      · exact ret ⟨_, rfl, rfl, hr⟩
      · step as ⟨n', hn''⟩
        obtain ⟨old, r', e', hr'⟩ := insert_eq core.core.clone.CloneGlobal reads_name hr n' (made, some fresh)
        have : n' = n := by rw [hn', hn'']
        simp only [hz, bind_tc_ok, e', uncurry_apply_pair]
        exact ret ⟨_, rfl, this ▸ hr', hr' ▸ hr.put ..⟩
    · intro it it' r e hr _
      simp only [desk.slots.Slots.seek_loop.body, e, bind_tc_ok]
      refine ret ⟨_, rfl, ?_⟩
      rw [hr, foldl_zipIdx (fun a y => if (look a (toName y)).isSome then a else put a (toName y) (made.val, some fresh)), fill,
        List.foldl_map]
  refine spec_bind inner fun r hr => ret ?_
  have same : ∀ k, k ∈ names.val.map toName ↔ k ∈ coded (toWanted x) := fun k => by
    rw [← h3, look_isSome, hn, List.map_map, ChainStreams.read]
    simp only [List.mem_map, Function.comp_def, exists_exists_and_eq_and]
  rw [fill_congr _ same good, hk] at hr
  simp only [toSlots, hr, hmade]
  rfl

/-- Each committee has at most 128 members. -/
theorem committee_le {sh : desk.shelf.Shelf P} (g : (toShelf sh).Good B) {ch : desk.Chain P} (hc : Known ch) {n : Name}
    {x : ℕ × List P} (h : (toShelf sh).committee (toChain H ch) n = some x) : x.2.length ≤ 128 := by
  unfold Spec.Shelf.committee at h
  split_ifs at h
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hc.lists.1
  · cases h
    cases e : (toShelf sh).voted.find? (·.1 = n.digest) with
    | none => exact hc.lists.2
    | some y => exact g.voted.2 y (List.mem_of_find?_eq_some e)
  all_goals
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
    exact (hc.named a ha).2

theorem hand_spec (w : Words64) (hP : Peers c o) {sh : desk.shelf.Shelf P} (g : (toShelf sh).Good B) {ch : desk.Chain P}
    (hc : Known ch) (s : desk.slots.Slots P S) (h : Rises (toSlots s).shards) (x : P × RName × alloc.vec.Vec U8)
    (jobs : alloc.vec.Vec (desk.slots.Shard P S)) (hl : s.arrived.val.length + jobs.val.length < 2 ^ 60) :
    desk.slots.Slots.hand c o z s (sh, ch) x jobs ⦃ r =>
      (toSlots r.1, r.2.val.map toShard) = Slots.hand (toShelf sh) (toChain H ch) (toSlots s, jobs.val.map toShard)
        (x.1, toName x.2.1, bytes x.2.2.val) ∧ Rises (toSlots r.1).shards ∧
      r.1.arrived.val.length + r.2.val.length ≤ s.arrived.val.length + jobs.val.length + 1 ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨p, n, b⟩ := x
  unfold desk.slots.Slots.hand Slots.hand
  simp only [uncurry_apply_pair]
  refine spec_bind (committee_spec (H := H) g.voted.1 ch n) fun y hy => ?_
  rw [← hy]
  rcases y with _ | ⟨at', names⟩
  · exact ret ⟨rfl, h, by simp⟩
  have len := committee_le g hc hy.symm
  simp only [uncurry_apply_pair, deref, bind_tc_ok, Option.map_some, Option.bind_some]
  refine spec_bind (place_spec hP _ p (by simpa using len)) fun k hk => ?_
  rw [show place names.val.val p = k.map (·.val) by simpa using hk.symm]
  rcases k with _ | k
  · exact ret ⟨rfl, h, by simp⟩
  obtain ⟨m, e, hm⟩ := remove_eq core.core.clone.CloneGlobal nameOrd reads_name (g := slotOf) h n
  have lk : look (toSlots s).shards (toName n) = (found toName s.shards n).map slotOf := look_read (g := slotOf) n
  simp only [e, bind_tc_ok, uncurry_apply_pair, Option.map_some, lk]
  cases hf : found toName s.shards n with
  | none =>
    have : read toName slotOf m = (toSlots s).shards := hm.trans (erase_of_none (by rw [hf] at lk; exact lk))
    exact ret ⟨by simp only [toSlots, this, Option.map_none], by simpa only [toSlots, this] using h, by simp⟩
  | some y =>
    obtain ⟨at'', slot⟩ := y
    obtain ⟨old, m', e', hm'⟩ := insert_eq core.core.clone.CloneGlobal reads_name (g := slotOf) (hm ▸ h.erase _) n (at'', none)
    rw [hm, put_erase] at hm'
    simp only [e', bind_tc_ok, uncurry_apply_pair, Option.map_some]
    cases slot with
    | none =>
      have : read toName slotOf m' = (toSlots s).shards := hm'.trans (put_same h (by rw [hf] at lk; exact lk))
      dsimp only
      step as ⟨v, hv⟩
      exact ⟨by simp [toSlots, this, hv], by simpa only [toSlots, this] using h, by simp [hv]; omega⟩
    | some v =>
      dsimp only
      step as ⟨v', hv⟩
      have r : Rises (read toName slotOf m') := hm' ▸ h.put ..
      exact ⟨by simp [toSlots, hm'], by simp [hv, toShard], r, by simp [hv]; omega⟩

theorem decode_spec (w : Words64) (hP : Peers c o) {sh : desk.shelf.Shelf P} (g : (toShelf sh).Good B) {ch : desk.Chain P}
    (hc : Known ch) (s : desk.slots.Slots P S) (h : Rises (toSlots s).shards) (hl : s.arrived.val.length < 2 ^ 60) :
    desk.slots.Slots.decode c o z s sh ch ⦃ r =>
      (toSlots r.2, r.1.val.map toShard) = (toSlots s).decode (toShelf sh) (toChain H ch) ⦄ := by
  unfold desk.slots.Slots.decode desk.slots.Slots.decode_loop
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  rw [alloc.vec.IntoIteratorVec.into_iter]
  erw [bind_tc_ok]
  refine into_loop _ (fun l (x : desk.slots.Slots P S × alloc.vec.Vec (desk.slots.Shard P S)) =>
    Rises (toSlots x.1).shards ∧ x.1.arrived.val.length + x.2.val.length + l.length ≤ s.arrived.val.length ∧
    (l.map fun y : P × RName × alloc.vec.Vec U8 => (y.1, toName y.2.1, bytes y.2.2.val)).foldl
      (Slots.hand (toShelf sh) (toChain H ch)) (toSlots x.1, x.2.val.map toShard) =
      (toSlots s).decode (toShelf sh) (toChain H ch)) _ _ _ ⟨h, by simp, by simp [Slots.decode, toSlots]⟩ ?_ ?_
  · rintro y l it it' ⟨r, jobs⟩ e ⟨h1, h2, h3⟩
    simp only [desk.slots.Slots.decode_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    simp only [List.length_cons] at h2
    refine spec_bind (hand_spec (H := H) w hP g hc r h1 y jobs (by omega)) fun ⟨r', jobs'⟩ ⟨a1, a2, a3⟩ => ?_
    exact ret ⟨_, rfl, a2, by dsimp only at a3 ⊢; omega, by rw [← h3, List.map_cons, List.foldl_cons, ← a1]⟩
  · rintro it it' ⟨r, jobs⟩ e ⟨-, -, h3⟩
    simp only [desk.slots.Slots.decode_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, h3⟩
end Lines

theorem lines (w : Words64) (hP : Peers c o) : Lines H c o := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  refine fun S z fresh hz => ⟨by simp [desk.slots.Slots.new, BTreeMapKVGlobal.new, toSlots], fun s h hl => ?_⟩
  have hl : s.shards.items.length + s.arrived.val.length < 2 ^ 60 := by simpa [toSlots] using hl
  refine ⟨fun n => ?_, fun p n b => ?_, ?_, fun n slot x => ?_, fun x hx hm => Lines.seek_spec w hz s h (by omega) x hx hm,
    fun B sh ch hc g => Lines.decode_spec w hP g hc s h (by omega)⟩
  · unfold desk.slots.Slots.seeks
    rw [contains_eq _ _ reads_name (g := Lines.slotOf) h]
    exact ret rfl
  · unfold desk.slots.Slots.arrive
    step as ⟨v, hv⟩
    simp [toSlots, hv]
  · unfold desk.slots.Slots.close desk.slots.Slots.close_loop
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    rw [alloc.vec.IntoIteratorVec.into_iter]
    erw [bind_tc_ok]
    refine spec_bind (Pₘ := fun v : alloc.vec.Vec _ => v.val = s.arrived.val.filter (3 ≤ ·.2.1.1.val)) ?_ fun v hv =>
      ret (by simp [toSlots, Slots.close, hv, List.filter_map, Function.comp_def]; congr)
    refine into_loop _ (fun l (v : alloc.vec.Vec (P × RName × alloc.vec.Vec U8)) => v.val.length + l.length ≤ s.arrived.val.length ∧
      v.val ++ l.filter (3 ≤ ·.2.1.1.val) = s.arrived.val.filter (3 ≤ ·.2.1.1.val)) _ _ _ ⟨by simp, by simp⟩ ?_ ?_
    · rintro ⟨p, ⟨k, d⟩, b⟩ l it it' v e ⟨h1, h2⟩
      have e3 : k ≥ streams.TABLE ↔ 3 ≤ k.val := by rw [ge_iff_le, UScalar.le_equiv, kinds.2.2.2.1]
      simp only [desk.slots.Slots.close_loop.body, e]
      erw [bind_tc_ok, uncurry_apply_pair]
      simp only [uncurry_apply_pair, e3, List.length_cons] at h1 ⊢
      split_ifs with q
      · step as ⟨v', hv'⟩
        exact ⟨_, rfl, by simp [hv']; omega, by simp [hv', ← h2, q]⟩
      · exact ret ⟨_, rfl, by omega, by simp [← h2, q]⟩
    · rintro it it' v e ⟨-, h2⟩
      simp only [desk.slots.Slots.close_loop.body, e]
      erw [bind_tc_ok, uncurry_apply_pair]
      simpa using h2
  · unfold desk.slots.Slots.back desk.slots.Slots.stands Slots.back
    have lk : look (toSlots s).shards (toName n) = (found toName s.shards n).map Lines.slotOf := look_read (g := Lines.slotOf) n
    obtain ⟨old, m, e, hm⟩ := insert_eq core.core.clone.CloneGlobal reads_name (g := Lines.slotOf) h n (slot, some x)
    rw [get_eq _ _ reads_name (g := Lines.slotOf) h, lk]
    rcases found toName s.shards n with _ | ⟨k, y⟩
    · simp
    · by_cases q : k = slot
      · subst q
        simp only [e, bind_tc_ok, uncurry_apply_pair, decide_true, if_true]
        exact ret (by rw [if_pos ⟨_, rfl, rfl⟩]; simp only [toSlots, hm])
      · have : k.val ≠ slot.val := fun z => q (UScalar.eq_of_val_eq z)
        simp [q, this]
end Refine.ChainDesk
