import Refine.ChainLocked.Proof.Keeps.Small
import Refine.Freshet.Proof.Parts
/-! # A block is final -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)

theorem _root_.Refine.Maps.Rises.look_filter' {K V κ : Type} [Keyed K κ] [LinearOrder κ] {l : List (K × V)} (h : Rises l) (p) (c : κ) :
    look (l.filter p) c = ((entryAt l c).filter p).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := rises_cons.1 h
    by_cases e : key x.1 = c
    · have : look (l.filter p) c = none := look_eq_none.2 fun y hy => e ▸ (hx y (List.mem_filter.1 hy).1).ne'
      cases q : p x <;> simp [q, look_cons, entryAt, e, this]
    · have := ih hl
      cases q : p x <;> simp_all [look_cons, entryAt]

variable [X : Ext]
theorem remove_all_spec (m : BTreeMap A48 record.After Global) (hm : Rises m.items) (old : Slice A48) :
    record.remove m old ⦃ z => z.items = m.items.filter (·.1 ∉ old.val) ⦄ := by
  unfold record.remove record.remove_loop
  refine index_loop _ (fun i (z : BTreeMap A48 record.After Global) => z.items = m.items.filter (·.1 ∉ old.val.take i))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi e hI
    have hz : Rises z.items := hI ▸ hm.filter _
    have hl : i.val < old.val.length := by simpa using hi
    simp only [record.remove_loop.body, e, bind_tc_ok]
    step with Slice.index_usize_spec as ⟨k, hk⟩
    step as ⟨_, z', _, hz'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz', hI, Maps.drop, List.filter_filter, List.take_succ_eq_append_getElem hl, ← hk]
    exact List.filter_congr fun x _ => by by_cases c : x.1 = k <;> simp [c, key_inj]
  · intro it it' z e hI
    simp only [record.remove_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hI, List.take_of_length_le (by simp)]⟩

theorem prune_spec (r : record.Records) (hr : RecordsGood r) (hw : Wide) (x : A48) (height : U64) (hl : r.blocks.items.length < 2 ^ 60) : r.prune x height ⦃ z =>
    ∃ m, z = { r with blocks := m } ∧ m.items = r.blocks.items.filter fun y => height.val < y.2.height.val ∨ y.1 = x ⦄ := by
  unfold Wide at hw
  unfold record.Records.prune record.Records.prune_loop
  step as ⟨it, hit⟩
  refine spec_bind (yields_loop _ it.items (fun pre (out : alloc.vec.Vec A48) =>
    out.val = (pre.filter fun y => ¬ (height.val < y.2.height.val ∨ y.1 = x)).map (·.1))
    (fun out => out.val = (it.items.filter fun y => ¬ (height.val < y.2.height.val ∨ y.1 = x)).map (·.1)) ?_ ?_
    (yields_iter it) [] _ rfl rfl) fun old ho => ?_
  · intro s s' st e hI
    simp [record.Records.prune_loop.body, e, hI]
  · intro pre y rest s s' st hall e hI
    have : st.val.length ≤ pre.length := by rw [hI, List.length_map]; exact List.length_filter_le ..
    have : pre.length < r.blocks.items.length := by have := congrArg List.length hall; simp [hit] at this; omega
    obtain ⟨k, a⟩ := y
    have ne : core.cmp.impls.PartialEqShared.ne (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8) k x =
      ok (decide (k ≠ x)) := array_ne k x
    simp only [record.Records.prune_loop.body, e, bind_tc_ok, uncurry_apply_pair, ne]
    split
    · have : ¬ height.val < a.height.val := by scalar_tac
      split
      · refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o ho => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
        simp_all [List.filter_append]
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by simp_all [List.filter_append]⟩)
    · have : height.val < a.height.val := by scalar_tac
      exact (spec_ok _).2 (.inl ⟨_, rfl, by simp_all [List.filter_append]⟩)
  step with remove_all_spec r.blocks hr.1 as ⟨m, hm⟩
  refine ⟨m, rfl, ?_⟩
  rw [hm, deref_val, ho, hit]
  refine List.filter_congr fun y hy => ?_
  refine decide_eq_decide.2 ⟨fun n => by_contra fun c => n (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using c⟩, rfl⟩), fun p n => ?_⟩
  obtain ⟨z, hz, e⟩ := List.mem_map.1 n
  obtain ⟨hz, q⟩ := List.mem_filter.1 hz
  have : z.2 = y.2 := Option.some.inj ((hr.1.look_of_mem hz).symm.trans (e ▸ hr.1.look_of_mem hy))
  rw [this, e] at q
  exact of_decide_eq_true q p

theorem finalized_spec (r : record.Records) (hr : RecordsGood r) (hw : Wide) (x : A48) (K : chain_core.committee.Committee) (hK : Formed K.members.val)
    (hb : r.blocks.items.length < 2 ^ 60) (hc : r.cards.items.length < 2 ^ 60) (L : U64) (h : chain_core.header.Header)
    (hL : 2 ≤ L.val) (hh : h.height.val + 1 < 2 ^ 64) (a) (ha : a ∈ (recordsOf r).blocks (dig x).1) : r.finalized L h x K ⦃ w z =>
      (settledOf w, recordsOf z) = (recordsOf r).finalized L.val (toHeader h) (dig x).1 (toCommittee K) a.board ∧ RecordsGood z ⦄ := by
  have r0 := hr.1
  have w := hw
  unfold Wide at w
  rw [blocks_dig] at ha
  obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 ha
  unfold record.Records.finalized
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  have some' : (look r.blocks.items (key x)).isSome := by rw [Option.mem_def.1 hy]; rfl
  step as ⟨y', hy'⟩
  obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
  step as ⟨b, hb⟩
  subst hb
  refine spec_bind (prune_spec r hr hw x h.height hb) fun p ⟨pb, hp, fp⟩ => ?_
  subst hp
  have cl : chain_core.committee.Committee.Insts.CoreCloneClone.clone K = ok K := by
    simp [chain_core.committee.Committee.Insts.CoreCloneClone.clone, vec_copy chain_core.committee.Member.Insts.CoreCloneClone fun _ => by
      simp [chain_core.committee.Member.Insts.CoreCloneClone.clone, array_clone]]
  obtain ⟨m, e1, r1, l1, f1⟩ : ∃ m, (if y'.board.running.val.isEmpty = true then do
        let (_, m1) ← BTreeMap.remove core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 core.cmp.OrdU64 r.cards e
        ok m1
      else do
        let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone y'.board.running
        let (_, m1) ← BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU64 r.cards e b1
        ok m1) = ok m ∧ Rises m.items ∧ m.items.length ≤ 2 ^ 60 ∧ funOf bytesOf m = fun k => if k = e.val then
          (if (boardOf y'.board).running = [] then none else some (boardOf y'.board).running) else funOf bytesOf r.cards k := by
    split
    · obtain ⟨⟨_, m⟩, e2, -, h2⟩ := spec_imp_exists (Maps.remove_spec core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 core.cmp.OrdU64 r.cards e hr.2.1)
      refine ⟨m, by simp [e2], h2 ▸ hr.2.1.drop _, h2 ▸ (length_drop_le _ _).trans hc.le, (funOf_drop _ h2).trans ?_⟩
      simp_all [boardOf, bytesOf]
    · obtain ⟨⟨_, m⟩, e2, -, h2⟩ := spec_imp_exists (insert_spec core.core.clone.CloneGlobal core.cmp.OrdU64 r.cards e hr.2.1 y'.board.running)
      refine ⟨m, by simp [bytes.bytes.Bytes.Insts.CoreCloneClone.clone, e2], h2 ▸ hr.2.1.put _ _, ?_, (funOf_put _ h2).trans ?_⟩
      · rw [h2, hr.2.1.length_put]; split <;> omega
      · simp_all [boardOf, bytesOf, bytes_eq_nil]
  simp only [cl, bytes.bytes.Bytes.is_empty, bind_tc_ok, e1, lift]
  step with keep_spec m _ _ r1 (by omega) as ⟨m2, h2⟩
  obtain ⟨t, et, ht⟩ : ∃ t, (if r.stored.2.next.val.isEmpty = true then do
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref y'.board.next
        record.tab_of s
      else ok none) = ok t ∧ t.map (bytes ·.val) = if (boardOf r.stored.2).next = [] then tabOf (boardOf y'.board).next else none := by
    split
    · obtain ⟨t, et, ht⟩ := spec_imp_exists (tab_of_spec y'.board.next)
      exact ⟨t, (bind_tc_ok ..).trans et, by simp_all [boardOf, bytesOf]⟩
    · exact ⟨none, rfl, by simp_all [boardOf, bytesOf, bytes_eq_nil]⟩
  obtain ⟨l, el, hl⟩ := spec_imp_exists (Refine.Chain.is_last_spec L h.height (by omega))
  obtain ⟨q, eq', hq⟩ := spec_imp_exists (board_eq_spec r.stored.2 y'.board)
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (Refine.Chain.is_turn_spec h)
  have good (s) : RecordsGood { r with blocks := pb, committee := some K, cards := m2, stored := s } :=
    ⟨fp ▸ r0.filter _, h2 ▸ r1.filter _, by simpa using hK⟩
  have rec' (s) : recordsOf { r with blocks := pb, committee := some K, cards := m2, stored := s } =
      { ((recordsOf r).finalized L.val (toHeader h) (dig x).1 (toCommittee K) (boardOf y'.board)).2 with stored := (s.1.val, boardOf s.2) } := by
    simp only [recordsOf, Records.finalized, funOf_keep _ h2, f1, fp, Option.map_some]
    congr 1
    · funext z
      rw [r0.look_filter', look]
      rcases ez : entryAt r.blocks.items (recordsOf.numbersOf z) with _ | v
      · rfl
      have kv : key v.1 = recordsOf.numbersOf z := by simpa using List.find?_some ez
      have : v.1 = x ↔ z = (dig x).1 := by rw [← key_inj, kv, key_dig, numbers_inj]
      by_cases c : h.height.val < v.2.height.val ∨ z = (dig x).1 <;>
        simp only [Option.filter_some, Option.map_some, this, afterOf, show (toHeader h).height.val = h.height.val from rfl, c] <;> rfl
    · funext k
      rw [show epochOf L.val ((toHeader h).height.val + 1) = e.val by rw [he, hi]; rfl]
      have : Inside (core.num.U64.saturating_sub e 2#u64) none k ↔ ¬ k + 2 < e.val := by
        have : (core.num.U64.saturating_sub e 2#u64).val = e.val - 2 := by
          simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        simp [Inside, this]
      simp only [this]
      split_ifs <;> first | rfl | omega
  have o1 : record.Records.open { r with blocks := pb, committee := some K, cards := m2 } = ok r.stored.2.next.val.isEmpty := rfl
  simp only [o1, bind_tc_ok, et]
  have hh' : (toHeader h).height.val = h.height.val := rfl
  have close (kept : Bool) (hk : kept = true ↔ h.height.val ≤ r.stored.1.val ∨ boardOf r.stored.2 = boardOf y'.board ∧ ¬ IsLast L.val h.height.val)
      (ret : Bool) (hret : ret = (y'.board.retired && !r.stored.2.retired)) :
      (settledOf ⟨t, ret, u, if kept then none else some (r.stored.2, y'.board)⟩,
        recordsOf { r with blocks := pb, committee := some K, cards := m2, stored := (if kept then r.stored.1 else h.height, y'.board) }) =
      (recordsOf r).finalized L.val (toHeader h) (dig x).1 (toCommittee K) (boardOf y'.board) := by
    rw [rec']
    simp only [Records.finalized, settledOf, ht, hret, hh', show (recordsOf r).stored = (r.stored.1.val, boardOf r.stored.2) from rfl, ← hk,
      show u = decide (toHeader h).IsTurn by simp [← hu]]
    cases kept <;> rfl
  obtain ⟨bl, cm, cs, ⟨sa, sb⟩, ask⟩ := r
  obtain ⟨yh, ⟨run, ret, nx⟩, yl⟩ := y'
  simp only [record.Board.Insts.CoreCloneClone.clone, bytes.bytes.Bytes.Insts.CoreCloneClone.clone, lift] at *
  by_cases c : h.height ≤ sa
  · have := close true (by simp; left; scalar_tac)
    cases ret <;> simp only [c, eu, bind_tc_ok, if_true, uncurry_apply_pair, Bool.false_eq_true, if_false] <;>
      exact (spec_ok _).2 ⟨this _ (by simp), good _⟩
  · have := close (q && !l) (by simp [← hq, ← hl]; scalar_tac)
    cases ret <;> cases q <;> cases l <;>
      simp only [c, eu, el, eq', bind_tc_ok, if_true, uncurry_apply_pair, Bool.false_eq_true, if_false, core.clone.impls.CloneBool.clone,
        not_true, not_false_eq_true, decide_true, decide_false] <;>
      exact (spec_ok _).2 ⟨this _ (by simp), good _⟩



end Refine.ChainLocked
