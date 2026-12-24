import Refine.ChainDesk.Proof.Base
import Refine.ChainDesk.Proof.EnsuredGood
/-! # The calls that read the shelf -/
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

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}

theorem holds_spec (g : Rises (toShelf s).pieces) (n : RName) :
    desk.shelf.Shelf.holds c o s n ⦃ b => b = true ↔ (toShelf s).Holds (toName n) ⦄ := by
  unfold desk.shelf.Shelf.holds
  rw [contains_eq _ _ reads_name (g := toPiece) g]
  exact ret Iff.rfl
theorem data_spec (g : Rises (toShelf s).pieces) (n : RName) :
    desk.shelf.Shelf.data c o s n ⦃ r => r.map (bytes ·.val) = (toShelf s).bytes (toName n) ⦄ := by
  unfold desk.shelf.Shelf.data
  rw [get_eq _ _ reads_name (g := toPiece) g, Spec.Shelf.bytes, toShelf, look_read]
  cases found toName s.pieces n <;> simp [bytes.bytes.Bytes.Insts.CoreCloneClone.clone, toPiece]
theorem uncoded_spec (g : Rises (toShelf s).pieces) (n : RName) :
    desk.shelf.Shelf.uncoded c o s n ⦃ b => b = true ↔ (toShelf s).Uncoded (toName n) ⦄ := by
  unfold desk.shelf.Shelf.uncoded
  rw [get_eq _ _ reads_name (g := toPiece) g, Spec.Shelf.Uncoded, toShelf, look_read]
  cases found toName s.pieces n <;> simp [toPiece]
theorem offer_spec (g : Rises (toShelf s).pieces) (n : RName) :
    desk.shelf.Shelf.offer c o s n ⦃ r => r.1.map (bytes ·.val) = (toShelf s).bytes (toName n).piece ∧
      r.2.map (bytes ·.val) = (toShelf s).ready (toName n) ⦄ := by
  obtain ⟨k, d⟩ := n
  unfold desk.shelf.Shelf.offer
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  rw [get_eq _ _ reads_name (g := toPiece) g, Spec.Shelf.bytes, Spec.Shelf.ready, ← piece_toName, toShelf, look_read]
  cases found toName s.pieces (k &&& ~~~streams.SHARD, d) with
  | none => simp
  | some x =>
    by_cases q : k &&& streams.SHARD = 0#u8
    · simp [q, isShard_iff, toPiece, bytes.bytes.Bytes.Insts.CoreCloneClone.clone]
    · cases e : x.fragment <;>
        simp [q, e, isShard_iff, toPiece, bytes.bytes.Bytes.Insts.CoreCloneClone.clone, core.option.Option.Insts.CoreCloneClone.clone]

theorem deque_index {T : Type} (d : alloc.collections.vec_deque.VecDeque T Global) (i : Usize) (h : i.val < d.items.length) :
    alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index d i = ok d.items[i.val] := by
  simp [alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index, h]
/-- The first item that passes q gives the value. -/
def first {T R : Type} (q : T → Bool) (f : T → R) (a : Option R) (x : T) : Option R := if a.isNone ∧ q x then some (f x) else a
theorem foldl_find {T R : Type} (q : T → Bool) (f : T → R) (l : List T) (r : Option R) :
    l.foldl (first q f) r = r.or ((l.find? q).map f) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; cases r <;> by_cases e : q x <;> simp [e, first]
theorem foldl_zipIdx {T α : Type} (g : α → T → α) (l : List T) (x : α) :
    l.zipIdx.foldl (fun a y => g a y.1) x = l.foldl g x := by
  rw [← List.foldl_map (f := Prod.fst) (g := g), List.zipIdx_map_fst]

theorem voters_spec (g : (toShelf s).voted.length ≤ 64) (d : Digest) : desk.shelf.Shelf.voters c o s d ⦃ r =>
    r.map (·.val.val) = ((toShelf s).voted.find? (·.1 = bytes d.val)).map (·.2) ⦄ := by
  have g : s.voted.items.length ≤ 64 := by simpa [toShelf] using g
  have := Rust.usize_big
  unfold desk.shelf.Shelf.voters desk.shelf.Shelf.voters_loop
  simp only [alloc.collections.vec_deque.VecDeque.len, bind_tc_ok]
  refine index_fold _ id (fun a y => first (fun z => decide (bytes z.1.val = bytes d.val)) (·.2) a y.1) (fun _ _ => True) _
    s.voted.items _ (Rust.usize_mk_val _ (by omega)) _ trivial ?_ ?_
  · intro i it it' x hi e _
    have ix := deque_index _ _ hi
    generalize s.voted.items[i.val] = y at ix ⊢
    obtain ⟨a, b⟩ := y
    cases x <;> by_cases q : a.val = d.val <;>
      simp [desk.shelf.Shelf.voters_loop.body, e, ix, alloc.sync.Arc.Insts.CoreCloneClone.clone, q, digest_eq, first]
  · intro it it' x e hx _
    simp only [desk.shelf.Shelf.voters_loop.body, e, bind_tc_ok]
    refine ret ⟨_, rfl, ?_⟩
    rw [foldl_zipIdx, foldl_find] at hx
    simp only [id] at hx
    simp [hx, toShelf, List.find?_map, Function.comp_def]

theorem names_spec (r : board.Roots) (n : RName) : desk.shelf.names r n ⦃ b => b = true ↔
    ∃ d ∈ (if (toName n).kind = 3 then (roots r).table else (roots r).keys), List.ofFn d = (toName n).digest ⦄ := by
  obtain ⟨k, d⟩ := n
  have e : k = streams.TABLE ↔ k.val = 3 := by rw [UScalar.eq_equiv, kinds.2.2.2.1]
  unfold desk.shelf.names
  simp only [uncurry_apply_pair, kind_toName, digest_toName, roots, e]
  by_cases q : k.val = 3 <;> simp only [q, if_true, if_false, bind_tc_ok]
  · cases r.table <;> simp [digest_eq, ← bytes_dig, -List.ofFn_succ]
  · cases r.keys <;> simp [digest_eq, ← bytes_dig, -List.ofFn_succ]

theorem committee_spec (g : (toShelf s).voted.length ≤ 64) (ch : desk.Chain P) (n : RName) :
    desk.shelf.Shelf.committee c o s ch n ⦃ r =>
      r.map (fun x => (x.1.val, x.2.val.val)) = (toShelf s).committee (toChain H ch) (toName n) ⦄ := by
  obtain ⟨k, d⟩ := n
  have e3 : k < streams.TABLE ↔ k.val < 3 := by rw [UScalar.lt_equiv, kinds.2.2.2.1]
  have e5 : k = streams.BLOCK ↔ k.val = 5 := by rw [UScalar.eq_equiv, kinds.2.2.2.2.2.1]
  unfold desk.shelf.Shelf.committee Spec.Shelf.committee
  simp only [uncurry_apply_pair, kind_toName, e3, e5, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok, lift]
  by_cases h3 : k.val < 3 <;> simp only [h3, if_true, if_false]
  on_goal 2 => by_cases h5 : k.val = 5 <;> simp only [h5, if_true, if_false]
  · cases hs : ch.session with
    | none => simp [toChain, hs]
    | some x =>
      have := x.round.hBounds
      have w : (core.convert.num.FromU64U16.from x.round).val = x.round.val := by simp
      dsimp only
      step as ⟨i, hi⟩
      simp [toChain, hs, session, hi]
  · refine spec_bind (voters_spec g d) fun r hr => ?_
    rw [digest_toName, ← hr]
    cases r <;> simp [toChain]
  · unfold desk.shelf.coming desk.shelf.coming_loop
    simp only [BTreeMap.iter, bind_tc_ok]
    refine iter_fold _ id (first (fun y => decide (∃ x ∈ (if k.val = 3 then (roots y.2.roots).table else (roots y.2.roots).keys),
      List.ofFn x = bytes d.val)) fun y => (y.1, y.2.names)) (fun _ _ => True) _ _ _ trivial ?_ ?_
    · rintro ⟨a, b⟩ l x n - - -
      simp only [desk.shelf.coming_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair,
        alloc.sync.Arc.Insts.CoreCloneClone.clone]
      cases x with
      | some z => simp [first]
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        refine spec_bind (names_spec b.roots (k, d)) fun q hq => ?_
        simp only [kind_toName, digest_toName] at hq
        simp only [first, id, decide_eq_true_eq]
        cases q
        · rw [if_neg Bool.false_ne_true, if_neg fun z => Bool.false_ne_true (hq.2 z.2)]; exact ret ⟨_, rfl, rfl, trivial⟩
        · rw [if_pos rfl, if_pos ⟨rfl, hq.1 rfl⟩]; exact ret ⟨_, rfl, rfl, trivial⟩
    · intro x hx _
      simp only [desk.shelf.coming_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
      refine ret ⟨_, rfl, ?_⟩
      rw [foldl_find] at hx
      simp only [id] at hx
      simp only [hx, toChain, ChainStreams.read, List.find?_map, Option.none_or, Option.map_map, digest_toName,
        Function.comp_def, toComing]
      exact congrArg _ (List.find?_congr fun _ _ => decide_eq_decide.2 Iff.rfl)

theorem knows_spec (g : (toShelf s).Good B) (ch : desk.Chain P) (n : RName) :
    desk.shelf.Shelf.knows c o s ch n ⦃ b => b = true ↔ (toShelf s).Knows (toChain H ch) (toName n) ⦄ := by
  unfold desk.shelf.Shelf.knows Spec.Shelf.Knows
  refine spec_bind (holds_spec g.maps.1 n) fun b hb => ?_
  cases b
  · obtain ⟨k, d⟩ := n
    have e5 : (k != streams.BLOCK) = true ↔ k.val ≠ 5 := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, kinds.2.2.2.2.2.1]
    have hn : ¬ (toShelf s).Holds (toName (k, d)) := fun z => by simpa using hb.2 z
    simp only [Bool.false_eq_true, if_false, uncurry_apply_pair, e5, kind_toName, hn, false_or]
    split_ifs with q
    · refine spec_bind (committee_spec (H := H) g.voted.1 ch (k, d)) fun r hr => ?_
      rw [← hr]; cases r <;> simp [q]
    · simp [q]
  · simp [hb.1 rfl]

theorem meets (x y : U128) {j : ℕ} (h : parties y = {j}) : (x &&& y != 0#u128) = true ↔ j ∈ parties x := by
  rw [ChainBoard.Proof.bne_zero_iff, ChainBoard.Proof.parties_and, h, ← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

theorem allowed_spec (hP : Peers c o) (g : Rises (toShelf s).readers) (ch : desk.Chain P) (hn : ch.names.val.length ≤ 128)
    (p : P) (n : RName) :
    desk.shelf.Shelf.allowed c o s ch p n ⦃ b => b = true ↔ (toShelf s).Allowed (toChain H ch) p (toName n) ⦄ := by
  obtain ⟨k, d⟩ := n
  unfold desk.shelf.Shelf.allowed Spec.Shelf.Allowed
  have e3 : k &&& ~~~streams.SHARD ≥ streams.TABLE ↔ 3 ≤ (toName (k, d)).piece.kind := by
    rw [← piece_toName, kind_toName, ge_iff_le, UScalar.le_equiv, kinds.2.2.2.1]
  simp only [uncurry_apply_pair, lift, bind_tc_ok, e3, deref]
  split_ifs with h3
  · simp [isShard_iff]
  · obtain ⟨⟨r, last⟩, e, hr⟩ := get_or_eq reads_name (g := fun x : U128 × U16 => (parties x.1, x.2.val)) g
      (BuiltinCopy _) (k, d) (0#u128, 0#u16)
    have hr' : ∀ j, (∃ x ∈ look (toShelf s).readers (toName (k, d)), j ∈ x.1) ↔ j ∈ parties r := by
      intro j
      have : parties r = _ := congrArg Prod.fst hr
      rw [this]
      show (∃ x ∈ look (toShelf s).readers _, _) ↔ j ∈ ((look (toShelf s).readers _).getD _).1
      cases look (toShelf s).readers (toName (k, d)) <;> simp
    simp only [e, bind_tc_ok, uncurry_apply_pair, hr']
    split_ifs with h0
    · simp [h0]
    · refine spec_bind (place_spec hP _ p (by simpa using hn)) fun j hj => ?_
      have hj : j.map (·.val) = place (toChain H ch).names p := by simpa [toChain] using hj
      rw [← hj]
      cases j with
      | none => simp
      | some j =>
        have := place_le hj.symm
        refine spec_bind (ChainBoard.Proof.only_parties j this.1 (this.2.trans hn)) fun y hy => ?_
        exact ret (by rw [meets _ _ hy]; simp)

theorem head_spec (w : Words64) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (p : board.Post) :
    desk.shelf.Shelf.head c o s st p ⦃ r => r.map (bytes ·.val) = (toShelf s).head st (post p) ⦄ := by
  unfold desk.shelf.Shelf.head Spec.Shelf.head
  refine spec_bind (data_spec g _) fun r hr => ?_
  rw [toName_named, kinds.1] at hr
  rw [show (post p).digest = dig p.digest from rfl, ← hr]
  cases r with
  | none => exact Rust.try_none rfl (by simp)
  | some b =>
    refine Rust.try_some ?_
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
    refine spec_bind (ChainBoard.Proof.Posts.fits_spec w st p b hs) fun y hy => ?_
    cases y
    · have : ¬ ChainBoard.Spec.Fits st (post p) (Rust.nats b.val) := fun z => by simpa using hy.2 z
      simp [Option.filter, this]
    · simp [Option.filter, hy.1 rfl]

theorem void_spec (hH : CallsAre H) :
    varve.log.part_digest (Array.to_slice (Std.Array.empty U8)) ⦃ d => dig d = H.part [] ⦄ :=
  (Refine.Seed.Log.Proof.writing H.toCalls hH.1).1 _

theorem part_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (p : board.Post)
    (j : U16) (hj : 1 ≤ j.val) : desk.shelf.Shelf.part c o s st p j ⦃ r => (toShelf s).part st (H.part []) (post p) j.val =
      (match r with | .Ok b => Except.ok (bytes b.val) | .Err n => Except.error (n.map toName)) ⦄ := by
  unfold desk.shelf.Shelf.part Spec.Shelf.part
  refine spec_bind (head_spec w g hs p) fun r hr => ?_
  rw [← hr]
  cases r with
  | none =>
    refine spec_bind (holds_spec g _) fun b hb => ?_
    rw [toName_named, kinds.1] at hb
    cases b
    · have : ¬ (toShelf s).Holds (named 0 (post p).digest) := fun z => by simpa using hb.2 z
      rw [if_neg this]; simp [toName_named, kinds.1, post]
    · have : (toShelf s).Holds (named 0 (post p).digest) := hb.1 rfl
      simp [this]
  | some b =>
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, Option.map_some, nums_bytes,
      bytes.bytes.Bytes.new, lift, bytes.bytes.Bytes.len]
    refine spec_bind (ChainBoard.Proof.Posts.part_spec b j hj) fun d hd => ?_
    rw [← hd]
    cases d with
    | none => simp
    | some d =>
      refine spec_bind (void_spec hH) fun v hv => ?_
      rw [digest_eq, bind_tc_ok, bytes_dig, bytes_dig, hv]
      by_cases q : dig d = H.part []
      · simp [q, Option.filter]
      · simp only [List.ofFn_inj, q, decide_false, Bool.false_eq_true, if_false, Option.map_some, Option.filter, ne_eq,
          not_false_eq_true, decide_true, if_true]
        refine spec_bind (data_spec g _) fun y hy => ?_
        rw [toName_named, kinds.2.1] at hy
        rw [← hy]
        cases y with
        | none => simp [toName_named, kinds.2.1]
        | some y =>
          refine spec_bind (ChainBoard.Proof.max_part_spec w hs p.step) fun m hm => ?_
          have e : Slice.len y ≤ m ↔ (bytes y.val).length ≤ maxPart st (post p).step := by
            rw [UScalar.le_equiv, hm]; simp [post]
          simp only [e, Option.map_some]
          split_ifs <;> simp

theorem stand_spec (x : board.Stage) :
    desk.shelf.stand x ⦃ b => b = true ↔ 2 ≤ ChainBoard.Spec.rank (ChainBoard.stage x) ⦄ := by
  unfold desk.shelf.stand
  cases x <;> simp [ChainBoard.Proof.stage_eq, ChainBoard.stage, ChainBoard.Spec.rank]
end Refine.ChainDesk
