import Refine.ChainDesk.Proof.Lookups
/-! # Grants, pieces, votes and tests of bundles -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart partOf)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}

theorem insert_found {K V K' V' : Type} [LinearOrder K'] {o : core.cmp.Ord K} {f : K → K'} {g : V → V'}
    {m : BTreeMap K V Global} (h : ChainStreams.Reads o f) (hm : Rises (read f g m)) (k : K) (v : V) : ∃ m',
    BTreeMap.insert core.core.clone.CloneGlobal o m k v = ok (found f m k, m') ∧
      read f g m' = put (read f g m) (f k) (g v) := by
  obtain ⟨old, m', e, h'⟩ := insert_eq core.core.clone.CloneGlobal h hm k v
  refine ⟨m', ?_, h'⟩
  have e' := e
  simp only [BTreeMap.insert, split_eq h k m.items (rises_read.1 hm), bind_tc_ok, uncurry_apply_pair, ok.injEq,
    Prod.mk.injEq] at e'
  rw [e, ← e'.1]; rfl

theorem shelf_new : desk.shelf.Shelf.new c o ⦃ s => ∀ B, Is B s {} ⦄ := by
  unfold desk.shelf.Shelf.new
  simp only [BTreeMapKVGlobal.new, alloc.collections.vec_deque.VecDequeTGlobal.new, bind_tc_ok]
  refine spec_bind new_spec fun x hx => ret fun B => ⟨?_, Shelf.fresh_good⟩
  simp [toShelf, hx]

theorem grant_eq (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B) (he : (toShelf s).streams.entries < 2 ^ 60)
    (n : RName) (S : U128) (round : U16) : desk.shelf.Shelf.grant c o s n S round ⦃ r =>
      toShelf r = (toShelf s).grant (toName n) (parties S) round.val ⦄ := by
  unfold desk.shelf.Shelf.grant Spec.Shelf.grant
  obtain ⟨⟨all, last⟩, e, hr⟩ := get_or_eq reads_name (g := fun x : U128 × U16 => (parties x.1, x.2.val)) g.maps.2.1
    (BuiltinCopy _) n (0#u128, round)
  have hr : (look (toShelf s).readers (toName n)).getD (∅, round.val) = (parties all, last.val) := by
    rw [hr]; simp [toShelf]
  simp only [e, bind_tc_ok, uncurry_apply_pair, lift, hr]
  refine spec_bind (core.cmp.Ord.max.trait_default_U16.spec _ _) fun m hm => ?_
  obtain ⟨old, m', e', h'⟩ := insert_eq core.core.clone.CloneGlobal reads_name
    (g := fun x : U128 × U16 => (parties x.1, x.2.val)) g.maps.2.1 n (all ||| S, m)
  have hm : m.val = max last.val round.val := by scalar_tac
  simp only [e', bind_tc_ok, uncurry_apply_pair, gt_iff_lt, UScalar.lt_equiv]
  split_ifs with q
  · refine spec_bind (renew_spec hP.toLawful w s.streams g.streams he n) fun x hx => ret ?_
    simp [toShelf, h', hx, hm]
  · exact ret (by simp [toShelf, h', hm])
theorem grant_spec (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B) (he : (toShelf s).streams.entries < 2 ^ 60)
    (n : RName) (S : U128) (round : U16) : desk.shelf.Shelf.grant c o s n S round ⦃ r =>
      Is B r ((toShelf s).grant (toName n) (parties S) round.val) ⦄ :=
  spec_mono (grant_eq w hP g he n S round) fun _ h => ⟨h, (Shelf.grant_keeps g ..).good⟩

/-- A loop that gathers the keys of the entries that fail a test. -/
theorem gather_keys {K V : Type} (body : Iter K V × alloc.vec.Vec K → Result (ControlFlow (Iter K V × alloc.vec.Vec K) (alloc.vec.Vec K)))
    (q : K × V → Bool) (l : List (K × V)) (hl : l.length ≤ Usize.max)
    (hs : ∀ y l' (x : alloc.vec.Vec K), x.val.length < Usize.max →
      body (⟨y :: l'⟩, x) ⦃ r => ∃ x', r = .cont (⟨l'⟩, x') ∧ x'.val = if q y then x.val else x.val ++ [y.1] ⦄)
    (hd : ∀ x, body (⟨[]⟩, x) = ok (.done x)) :
    loop body (⟨l⟩, alloc.vec.Vec.new K) ⦃ r => r.val = (l.filter fun y => !q y).map (·.1) ⦄ := by
  refine iter_fold body (·.val) (fun a y => if q y then a else a ++ [y.1]) (fun n x => x.val.length ≤ n) _ l _ (by simp) ?_ ?_
  · intro y l' x n _ hn hx
    refine spec_mono (hs y l' x (by omega)) ?_
    rintro _ ⟨x', rfl, e⟩
    refine ⟨x', rfl, e, ?_⟩
    rw [e]; split_ifs
    · omega
    · simp; omega
  · intro x hx _
    rw [hd]
    refine ret ⟨_, rfl, ?_⟩
    have : ∀ (l : List (K × V)) a, l.foldl (fun a y => if q y then a else a ++ [y.1]) a =
        a ++ (l.filter fun y => !q y).map (·.1) := by
      intro l; induction l with
      | nil => simp
      | cons y l ih => intro a; rw [List.foldl_cons, ih]; cases e : q y <;> simp [e]
    simpa [this] using hx

/-- The removal of the keys of the entries that fail a test. -/
theorem remove_failing {K V K' V' : Type} [LinearOrder K'] {o : core.cmp.Ord K} {f : K → K'} {g : V → V'}
    {m : BTreeMap K V Global} (h : ChainStreams.Reads o f) (hm : Rises (read f g m)) (q : K' × V' → Bool)
    (gone : alloc.vec.Vec K) (e : gone.val = (m.items.filter fun y => !q (f y.1, g y.2)).map (·.1)) :
    streams.remove_all o m (alloc.vec.Vec.deref gone) ⦃ m' => read f g m' = (read f g m).filter q ⦄ := by
  refine spec_mono (remove_all_spec h hm _) fun m' hm' => ?_
  rw [hm', ← erase_failing hm q]
  congr 1
  simp [alloc.vec.Vec.deref, e, ChainStreams.read, List.filter_map, Function.comp_def]

theorem stays_spec (k : U8) (since : U64) (round : Option U64) (epoch : U64) : desk.shelf.stays k since round epoch =
    ok (decide (if 3 ≤ k.val then k.val = 5 ∨ epoch.val ≤ since.val else ∃ r ∈ round.map (·.val), r ≤ since.val)) := by
  have e3 : k ≥ streams.TABLE ↔ 3 ≤ k.val := by rw [ge_iff_le, UScalar.le_equiv, kinds.2.2.2.1]
  have e5 : k = streams.BLOCK ↔ k.val = 5 := by rw [UScalar.eq_equiv, kinds.2.2.2.2.2.1]
  unfold desk.shelf.stays
  simp only [e3, e5]
  split_ifs with a b
  · simp [b]
  · simp [b]
  · cases round <;> simp

/-- The test of forget. -/
def kept (round : Option ℕ) (epoch : ℕ) (x : Name × Piece) : Bool :=
  decide (if 3 ≤ x.1.kind then x.1.kind = 5 ∨ epoch ≤ x.2.since else ∃ r ∈ round, r ≤ x.2.since)
theorem forget_as (t : Spec.Shelf P) (round : Option ℕ) (epoch : ℕ) : t.forget round epoch =
    { t with pieces := t.pieces.filter (kept round epoch)
             readers := t.readers.filter fun x => (look (t.pieces.filter (kept round epoch)) x.1.piece).isSome
             streams := t.streams.forget fun n => (look (t.pieces.filter (kept round epoch)) n).isSome } := by
  have : ∀ p : Name × Piece → Bool, (∀ x, p x = true ↔ kept round epoch x = true) →
      t.pieces.filter p = t.pieces.filter (kept round epoch) := fun p h => List.filter_congr fun x _ => Bool.eq_iff_iff.2 (h x)
  unfold Spec.Shelf.forget
  dsimp only
  rw [this _ fun x => by by_cases z : 3 ≤ x.1.kind <;> simp only [kept, z, if_true, if_false, decide_eq_true_eq]]

theorem forget_eq (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B)
    (hl : (toShelf s).pieces.length + (toShelf s).readers.length < 2 ^ 60) (he : (toShelf s).streams.entries < 2 ^ 60)
    (round : Option U64) (epoch : U64) : desk.shelf.Shelf.forget c o s round epoch ⦃ r =>
      toShelf r = (toShelf s).forget (round.map (·.val)) epoch.val ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have hl : s.pieces.items.length + s.open.items.length < 2 ^ 60 := by simpa [toShelf] using hl
  rw [forget_as]
  unfold desk.shelf.Shelf.forget desk.shelf.Shelf.aged desk.shelf.Shelf.aged_loop
    desk.shelf.Shelf.closed desk.shelf.Shelf.closed_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  generalize hq : kept (round.map (·.val)) epoch.val = q
  refine spec_bind (gather_keys _ (fun y => q (toName y.1, toPiece y.2)) _ (by omega) ?_ ?_) fun gone hg => ?_
  · rintro ⟨⟨k, d⟩, x⟩ l v hv
    simp only [desk.shelf.Shelf.aged_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, stays_spec]
    have : q (toName (k, d), toPiece x) = decide (if 3 ≤ k.val then k.val = 5 ∨ epoch.val ≤ x.at.val
        else ∃ r ∈ round.map (·.val), r ≤ x.at.val) := by rw [← hq]; exact decide_eq_decide.2 Iff.rfl
    rw [← this]
    cases q (toName (k, d), toPiece x)
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨z, hz⟩
      exact ⟨_, rfl, hz⟩
    · simp
  · intro x; simp [desk.shelf.Shelf.aged_loop.body]
  refine spec_bind (remove_failing reads_name (g := toPiece) g.maps.1 q gone hg) fun pieces hp => ?_
  have hr : Rises (read toName toPiece pieces) := hp ▸ g.maps.1.filter q
  have hp : read toName toPiece pieces = (toShelf s).pieces.filter q := hp
  rw [← hp]
  refine spec_bind (gather_keys _ (fun y => (look (read toName toPiece pieces) (toName y.1).piece).isSome) _ (by omega) ?_ ?_)
    fun gone hg => ?_
  · rintro ⟨⟨k, d⟩, x⟩ l v hv
    simp only [desk.shelf.Shelf.closed_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, lift,
      contains_eq _ _ reads_name hr, piece_toName]
    cases (look (read toName toPiece pieces) (toName (k, d)).piece).isSome
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨z, hz⟩
      exact ⟨_, rfl, hz⟩
    · simp
  · intro x; simp [desk.shelf.Shelf.closed_loop.body]
  refine spec_bind (remove_failing reads_name (g := fun x : U128 × U16 => (parties x.1, x.2.val)) g.maps.2.1
    (fun y => (look (read toName toPiece pieces) y.1.piece).isSome) gone hg) fun readers hr' => ?_
  refine spec_bind (forget_spec hP.toLawful w s.streams g.streams he _ _ pieces
    (fun n => (look (read toName toPiece pieces) n).isSome) fun n => contains_eq core.core.clone.CloneGlobal nameOrd reads_name hr n) fun x hx => ret ?_
  simp only [toShelf, hr', hx]

theorem change_spec (g : Rises (toShelf s).pieces) (n : RName) : ∃ back,
    BTreeMap.get_mut core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket RName) nameOrd nameOrd s.pieces n =
      ok (found toName s.pieces n, back) ∧ ((found toName s.pieces n).isSome ↔ (toShelf s).Holds (toName n)) ∧
    (found toName s.pieces n = none → ∀ f, toShelf { s with pieces := back none } = (toShelf s).change (toName n) f) ∧
    ∀ x, found toName s.pieces n = some x → ∀ f y, toPiece y = f (toPiece x) →
      toShelf { s with pieces := back (some y) } = (toShelf s).change (toName n) f := by
  obtain ⟨back, e, h0, h1, h2⟩ := change_eq reads_name (g := toPiece) g n
  have h1 : look (toShelf s).pieces (toName n) = (found toName s.pieces n).map toPiece := h1.symm
  refine ⟨back, e, by simp [Spec.Shelf.Holds, h1], fun hn f => ?_, fun x hx f y hy => ?_⟩
  · simp [Spec.Shelf.change, h1, hn, h0]
  · simp only [Spec.Shelf.change, h1, hx, Option.map_some, Option.getD_some, ← hy]
    simp only [toShelf, h2 y (by simp [hx])]

theorem renew_eq (g : Rises (toShelf s).pieces) (n : RName) (since : U64) : desk.shelf.Shelf.renew c o s n since ⦃ r =>
    toShelf r.2 = (toShelf s).renew (toName n) since.val ∧ (r.1 = true ↔ (toShelf s).Holds (toName n)) ⦄ := by
  obtain ⟨back, e, h0, h1, h2⟩ := change_spec g n
  unfold desk.shelf.Shelf.renew
  simp only [e, bind_tc_ok, uncurry_apply_pair, ← h0]
  cases hf : found toName s.pieces n with
  | none => exact ret ⟨h1 hf _, by simp⟩
  | some x =>
    refine spec_bind (core.cmp.Ord.max.trait_default_U64.spec _ _) fun m hm => ret ⟨h2 x hf _ _ ?_, by simp⟩
    have hm : m.val = max x.at.val since.val := by scalar_tac
    simp [toPiece, hm]

theorem fragment_eq (g : Rises (toShelf s).pieces) (n : RName) (b : Slice U8) : desk.shelf.Shelf.fragment c o s n b ⦃ r =>
    toShelf r = (toShelf s).fragment (toName n) (bytes b.val) ⦄ := by
  obtain ⟨back, e, h0, h1, h2⟩ := change_spec g n
  unfold desk.shelf.Shelf.fragment
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  cases hf : found toName s.pieces n with
  | none => exact ret (h1 hf _)
  | some x => exact ret (h2 x hf _ _ rfl)
theorem Short.bytes {b : Slice U8} (h : Short b) : (bytes b.val).length < 2 ^ 32 := by simpa [Short] using h
theorem fragment_spec (g : (toShelf s).Good B) (n : RName) (b : Slice U8) (hb : Short b) :
    desk.shelf.Shelf.fragment c o s n b ⦃ r => Is B r ((toShelf s).fragment (toName n) (bytes b.val)) ⦄ :=
  spec_mono (fragment_eq g.maps.1 n b) fun _ h => ⟨h, (Shelf.fragment_keeps g _ hb.bytes).good⟩

theorem put_eq (g : Rises (toShelf s).pieces) (n : RName) (b : Slice U8) (since : U64) :
    desk.shelf.Shelf.put c o s n b since ⦃ r => toShelf r = (toShelf s).put (toName n) (bytes b.val) since.val ⦄ := by
  unfold desk.shelf.Shelf.put Spec.Shelf.put
  refine spec_bind (renew_eq g n since) ?_
  rintro ⟨held, t⟩ ⟨h1, h2⟩
  simp only [uncurry_apply_pair]
  cases held
  · have hn : ¬ (toShelf s).Holds (toName n) := fun z => by simpa using h2.2 z
    have h1 : toShelf t = toShelf s := by
      rw [h1, Spec.Shelf.renew, Spec.Shelf.change]
      have : look (toShelf s).pieces (toName n) = none := by simpa [Spec.Shelf.Holds] using hn
      simp [this]
    obtain ⟨m, e, hm⟩ := insert_found reads_name (g := toPiece) (m := t.pieces) (show Rises (toShelf t).pieces from h1 ▸ g) n
      { data := b, «at» := since, fragment := none }
    simp only [Bool.false_eq_true, if_false, e, bind_tc_ok, uncurry_apply_pair]
    rw [if_neg hn, ← h1]
    exact ret (by simp only [toShelf, hm]; rfl)
  · simpa [h2.1 rfl] using h1
theorem put_spec (g : (toShelf s).Good B) (n : RName) (b : Slice U8) (since : U64) (hb : Short b) :
    desk.shelf.Shelf.put c o s n b since ⦃ r => Is B r ((toShelf s).put (toName n) (bytes b.val) since.val) ⦄ :=
  spec_mono (put_eq g.maps.1 n b since) fun _ h => ⟨h, (Shelf.put_keeps g _ hb.bytes _).good⟩

theorem vote_spec (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B) (he : (toShelf s).streams.entries < 2 ^ 60)
    (voters : alloc.sync.Arc (alloc.vec.Vec P)) (height : U64) (d : Digest) (b : Slice U8) (hv : voters.val.length ≤ 128)
    (hb : Short b) : desk.shelf.Shelf.vote c o s voters height d b ⦃ r =>
      Is B r ((toShelf s).vote voters.val.val height.val (bytes d.val) (bytes b.val)) ⦄ := by
  refine spec_mono (P₀ := fun r => toShelf r = _) ?_ fun _ h => ⟨h, (Shelf.vote_keeps g hv _ _ hb.bytes).good⟩
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have five : ∀ d : Digest, toName (streams.BLOCK, d) = toLex (5, bytes d.val) := fun d => by simp [toName, kinds.2.2.2.2.2.1]
  have more : ∀ d : Digest, toName (streams.BLOCK ||| streams.SHARD, d) = toLex (13, bytes d.val) := fun d => by
    simp only [toName, shard_or, kinds.2.2.2.2.2.1]; rfl
  obtain ⟨m, e, hm⟩ := insert_found reads_name (g := toPiece) g.maps.1 (streams.BLOCK, d)
    { data := b, «at» := height, fragment := none }
  have hh : (toShelf s).Holds (toLex (5, bytes d.val)) ↔ (found toName s.pieces (streams.BLOCK, d)).isSome := by
    rw [Spec.Shelf.Holds, ← five, toShelf, look_read]; simp
  have hl : s.voted.items.length ≤ 64 := by simpa [toShelf] using g.voted.1
  unfold desk.shelf.Shelf.vote Spec.Shelf.vote
  simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
  obtain ⟨vd, ev, hvd, hlen⟩ : ∃ vd : alloc.collections.vec_deque.VecDeque _ Global,
      (if core.option.Option.is_none (found toName s.pieces (streams.BLOCK, d)) = true
        then alloc.collections.vec_deque.VecDeque.push_back s.voted (d, voters) else ok s.voted) = ok vd ∧
      (if (toShelf s).Holds (toLex (5, bytes d.val)) then (toShelf s).voted else (toShelf s).voted ++ [(bytes d.val, voters.val.val)]) =
        vd.items.map (fun x => (bytes x.1.val, x.2.val.val)) ∧ vd.items.length ≤ 65 := by
    rw [hh]
    cases found toName s.pieces (streams.BLOCK, d) with
    | none => exact ⟨_, rfl, by simp [toShelf], by simp; omega⟩
    | some x => exact ⟨_, rfl, by simp [toShelf], by omega⟩
  rw [ev, hvd, ← five d]
  obtain ⟨items⟩ := vd
  have hi : (⟨BitVec.ofNat _ items.length⟩ : Usize) > desk.RECENT ↔ 64 < items.length := by
    rw [gt_iff_lt, UScalar.lt_equiv, recent, Rust.usize_mk_val _ (by dsimp only at hlen; omega)]
  have hm : read toName toPiece m = put (toShelf s).pieces (toName (streams.BLOCK, d)) ⟨bytes b.val, height.val, none⟩ := hm
  simp only [bind_tc_ok, alloc.collections.vec_deque.VecDeque.len, hi, ← hm, alloc.collections.vec_deque.VecDeque.pop_front,
    uncurry_apply_pair]
  cases items with
  | nil =>
    have : s.voted.items = [] := by
      split_ifs at hvd <;> simp [toShelf] at hvd
      exact hvd
    simp [toShelf, this]
  | cons x later =>
    obtain ⟨old, v⟩ := x
    simp only [List.length_cons, List.map_cons, List.length_map, Nat.lt_succ_iff, List.head?_cons, List.tail_cons,
      uncurry_apply_pair]
    split_ifs with q
    · obtain ⟨m', e', hm'⟩ := remove_eq core.core.clone.CloneGlobal nameOrd reads_name (g := toPiece) (m := m)
        (hm ▸ g.maps.1.put _ _) (streams.BLOCK, old)
      simp only [e', bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (renew_spec hP.toLawful w s.streams g.streams he _) fun y hy => ret ?_
      simp only [toShelf, hm', hy, five, more]
    · exact ret (by simp [toShelf])

theorem unbundled_spec (g : (toShelf s).Good B) (key : U16 × U16 × Digest) (turn : U64)
    (parts : Option (alloc.vec.Vec (Digest × Slice U8)))
    (hp : ∀ v ∈ parts, ∀ x ∈ v.val, Short x.2) : desk.shelf.Shelf.unbundled c o s key turn parts ⦃ r =>
      Is B r.2 ((toShelf s).unbundled (toKey key) turn.val (parts.map toParts)).1 ∧
        r.1 = ((toShelf s).unbundled (toKey key) turn.val (parts.map toParts)).2 ⦄ := by
  have good := (Shelf.unbundled_keeps g (toKey key) turn.val (parts.map toParts) (by
    rintro _ hl x hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hp v hv y hy).bytes)).good
  refine spec_mono (P₀ := fun r => toShelf r.2 = _ ∧ _) ?_ fun _ h => ⟨⟨h.1, good⟩, h.2⟩
  unfold desk.shelf.Shelf.unbundled Spec.Shelf.unbundled
  have et : (turn != s.turn) = true ↔ ¬ turn.val = (toShelf s).turn := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]; rfl
  by_cases qt : turn.val = (toShelf s).turn
  on_goal 2 => rw [if_pos (et.2 qt), if_neg fun z => qt z.1]; exact ret ⟨rfl, rfl⟩
  rw [if_neg fun z => et.1 z qt]
  simp only [qt, true_and]
  rw [contains_eq _ _ reads_shown (g := id) g.maps.2.2, bind_tc_ok]
  show (if (look (toShelf s).bundles (toKey key)).isSome = true then _ else _) ⦃ _ ⦄
  split_ifs with q
  on_goal 2 => exact ret ⟨rfl, rfl⟩
  obtain ⟨m, e, hm⟩ := insert_found reads_shown (g := id) g.maps.2.2 key (some (core.option.Option.is_some parts))
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have h0 : toShelf { s with bundles := m } =
      { toShelf s with bundles := put (toShelf s).bundles (toKey key) (some (parts.map toParts).isSome) } := by
    simp [toShelf, hm]
  rw [← h0]
  have g0 : Rises (toShelf { s with bundles := m }).pieces := g.maps.1
  generalize ({ s with bundles := m } : desk.shelf.Shelf P) = t at g0
  cases parts with
  | none => exact ret ⟨rfl, rfl⟩
  | some v =>
    obtain ⟨round, rest⟩ := key
    simp only [uncurry_apply_pair, Option.map_some, Option.getD_some]
    refine spec_bind (Pₘ := fun r => toShelf r = (toParts v).foldl
      (fun s x => s.put (toLex (1, x.1)) x.2 round.val) (toShelf t)) ?_ fun r hr => ret ⟨hr, rfl⟩
    unfold desk.shelf.Shelf.put_parts desk.shelf.Shelf.put_parts_loop
    rw [alloc.vec.IntoIteratorVec.into_iter]
    erw [bind_tc_ok]
    refine into_loop _ (fun l (x : desk.shelf.Shelf P) => Rises (toShelf x).pieces ∧
      (l.map fun x : Digest × Slice U8 => (bytes x.1.val, bytes x.2.val)).foldl (fun s x => s.put (toLex (1, x.1)) x.2 round.val)
        (toShelf x) = (toParts v).foldl (fun s x => s.put (toLex (1, x.1)) x.2 round.val) (toShelf t)) _ _ _ ⟨g0, rfl⟩ ?_ ?_
    · rintro ⟨d, b⟩ l it it' x e ⟨h1, h2⟩
      simp only [desk.shelf.Shelf.put_parts_loop.body, e]
      erw [bind_tc_ok, uncurry_apply_pair]
      simp only [lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (put_eq h1 _ _ _) fun y hy => ret ⟨_, rfl, ?_, ?_⟩
      · rw [hy, Spec.Shelf.put]
        split_ifs
        · rw [Spec.Shelf.renew, Spec.Shelf.change]
          cases look (toShelf x).pieces _
          exacts [h1, h1.put _ _]
        · exact h1.put _ _
      · rw [hy, ← h2]; simp [toName, kinds.2.1]
    · rintro it it' x e ⟨-, h2⟩
      simp only [desk.shelf.Shelf.put_parts_loop.body, e]
      erw [bind_tc_ok, uncurry_apply_pair]
      exact ret ⟨_, rfl, h2⟩

theorem nums_inj {a b : Common.Bytes} (h : nums a = nums b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => Fin.ext) h

theorem run_spec (w : Words64) (hH : CallsAre H) (t : desk.shelf.Unbundle) : desk.shelf.Unbundle.run t ⦃ r =>
    ∀ l, r.map toParts = some l ↔ ∃ parts : List Common.Bytes, (toTest t).Passes H.part (parts.map nums) ∧
      l = parts.map fun b => (List.ofFn (H.part (nums b)), b) ⦄ := by
  unfold desk.shelf.Unbundle.run
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have e : (Slice.len t.bundle != UScalar.cast .Usize t.size) = true ↔ ¬ (toTest t).bundle.length = (toTest t).size := by
    have : (UScalar.cast .Usize t.size).val = t.size.val := by scalar_tac
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, this]; simp [toTest]
  simp only [bytes.bytes.Bytes.len, lift, bind_tc_ok, e, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, Test.Passes]
  split_ifs with q
  on_goal 2 => exact ret (by simp [q])
  refine spec_mono (ChainBoard.Proof.Posts.unbundle_spec hH.1 _ _ _ _) fun r hr l => ?_
  simp only [q, true_and]
  have key : ∀ v : alloc.vec.Vec (Digest × Slice U8), ∀ parts : List Common.Bytes,
      (v.val.map fun x => (dig x.1, Rust.nats x.2.val)) = (parts.map nums).map (fun p => (H.part p, p)) ↔
      toParts v = parts.map fun b => (List.ofFn (H.part (nums b)), b) := by
    intro v parts
    unfold toParts
    generalize v.val = u
    induction u generalizing parts with
    | nil => cases parts <;> simp
    | cons x u ih =>
      cases parts with
      | nil => simp
      | cons b parts =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq, ih]
        simp only [Prod.mk.injEq, bytes_dig x.1, List.ofFn_inj, ← nums_bytes]
        exact and_congr_left fun _ => and_congr_right fun _ => ⟨nums_inj, congrArg _⟩
  constructor
  · intro h
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps, h1, h2⟩ := (hr _).1 rfl
    have e : ps = (v.val.map fun x => bytes x.2.val).map nums := by
      simpa [Function.comp_def] using (congrArg (List.map Prod.snd) h2).symm
    subst e
    exact ⟨_, by simpa [toTest] using h1, (key v _).1 h2⟩
  · rintro ⟨parts, h1, rfl⟩
    obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 ((hr _).2 ⟨_, by simpa [toTest] using h1, rfl⟩)
    exact congrArg some ((key v parts).1 hv)

theorem closed_due (closed : Closed) (round : U16) : desk.shelf.due closed round ⦃ r =>
    r.2.items.map (fun x => (x.1.val, x.2)) = Spec.due (closed.items.map fun x => (x.1.val, x.2)) round.val ∧
      r.1 = r.2.items.head? ⦄ := by
  unfold desk.shelf.due desk.shelf.due_loop
  refine spec_bind (Pₘ := fun x : Closed => x.items.map (fun x => (x.1.val, x.2)) =
    Spec.due (closed.items.map fun x => (x.1.val, x.2)) round.val) ?_ ?_
  · refine loop.spec_decr_nat (fun x : Closed => x.items.length) (fun x : Closed =>
      Spec.due (x.items.map fun x => (x.1.val, x.2)) round.val = Spec.due (closed.items.map fun x => (x.1.val, x.2)) round.val)
      _ _ _ ?_ rfl
    rintro ⟨l⟩ h
    unfold desk.shelf.due_loop.body
    cases l with
    | nil => simpa [alloc.collections.vec_deque.VecDeque.is_empty, Spec.due] using h
    | cons x l =>
      obtain ⟨a, b⟩ := x
      simp only [← h]
      by_cases q : a.val < round.val <;>
        simp [alloc.collections.vec_deque.VecDeque.is_empty, alloc.collections.vec_deque.VecDeque.pop_front,
          alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index, q, Spec.due]
  · rintro ⟨l⟩ h
    cases l with
    | nil => simpa [alloc.collections.vec_deque.VecDeque.is_empty] using h
    | cons x l =>
      obtain ⟨a, b⟩ := x
      simpa [alloc.collections.vec_deque.VecDeque.is_empty, alloc.sync.Arc.Insts.CoreCloneClone.clone,
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index] using h
end Refine.ChainDesk
