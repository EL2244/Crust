import Refine.ChainLocked.Proof.Held.State
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [Lock] {O : Oracles} {s : Setting} [X : Ext]

omit X in
theorem state_new (n : Usize) (hn : n.val = s.n) : held.State.new n ⦃ y => stateOf y = .new s.n ∧ StateGood O s y ∧ Calm y ⦄ := by
  unfold held.State.new
  step as ⟨m, hm⟩
  step as ⟨v, hv⟩
  refine ⟨by simp [stateOf, listOf, State.new, hm, hv, nats, hn], ⟨by simp [hm], by simp [hm], by simp [hv, hn], by simp [hm]⟩, ?_⟩
  simp [Calm, hm]

/-- What a gather has not shown. -/
def unseenOf (g : Gather) : List Bytes := (g.kind false).unseen.toList ++ (g.kind true).unseen.toList
theorem put_all_spec (e : Node) (H : Slice held.Gather) (h : ∀ g ∈ H.val, GatherGood O s g) :
    held.put_all host e H ⦃ z => z = { e with out := e.out ++ (H.val.map gatherOf).flatMap unseenOf } ⦄ := by
  unfold held.put_all held.put_all_loop
  refine index_loop _ (fun i (z : Node) => z = { e with out := e.out ++ ((H.val.take i).map gatherOf).flatMap unseenOf })
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi ne hI
    have hl : i.val < H.val.length := by simpa using hi
    have hg := h _ (List.getElem_mem hl)
    obtain ⟨a, a1, a2, -⟩ := hg.kind false
    obtain ⟨b, b1, b2, -⟩ := hg.kind true
    simp only [held.put_all_loop.body, ne, bind_tc_ok, uncurry_apply_pair, at_slice (List.getElem?_eq_getElem hl),
      at_vec (i := 0#usize) a1, at_vec (i := 1#usize) b1]
    refine spec_bind (put_spec _ _) fun z1 h1 => spec_bind (put_spec _ _) fun z2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h2, h1, hI, List.take_succ_eq_append_getElem hl, List.map_append, List.flatMap_append]
    simp [unseenOf, a2, b2, kindOf]
  · intro it it' z ne hI
    simp only [held.put_all_loop.body, ne, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hI⟩

theorem again_spec (y) (e : Node) (hy : StateGood O s y) {n} (he : NodeGood n e) :
    held.State.again host y e ⦃ z => envOf z = (stateOf y).again (envOf e) ∧ NodeGood n z ⦄ := by
  unfold held.State.again held.State.again_loop
  step as ⟨it, hit⟩
  let after (l : List (alloc.vec.Vec held.Gather)) : Node := { e with out := e.out ++ l.flatMap fun H => (gathersOf H).flatMap unseenOf }
  refine spec_mono (yields_loop _ it.items (fun pre z => z = after pre) (· = after it.items) ?_ ?_ (yields_values it) [] _ rfl
    (by simp [after])) ?_
  · intro a a' z ne hI
    simp only [held.State.again_loop.body, ne, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hI⟩
  · intro pre H rest a a' z all ne hI
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (show H ∈ y.gathers.items.map (·.2) by rw [← hit, all]; simp)
    simp only [held.State.again_loop.body, ne, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (put_all_spec z w.2.deref (by simpa using (hy.held w hw).2.2.2)) fun z1 h1 => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    simp [h1, hI, after]
  · rintro _ rfl
    refine ⟨?_, he⟩
    simp only [after, envOf, State.again, stateOf, listOf, hit, List.flatMap_map]
    rfl

theorem knows_spec (y) (hy : StateGood O s y) (view : U64) (M : Slice U8) (k c) : held.State.knows y view M k c ⦃ b z =>
    (b, stateOf z) = (stateOf y).knows view.val (bytesOf M) k (certOf c) ∧ StateGood O s z ⦄ := by
  unfold held.State.knows
  obtain ⟨m, em, hm⟩ := remove_eq y.gathers view hy.rises
  simp only [em, bind_tc_ok, uncurry_apply_pair]
  rcases e : look y.gathers.items view.val with _ | H
  · have : m = y.gathers := map_ext (hm.trans (drop_none e))
    subst this
    exact (spec_ok _).2 ⟨by simp [State.knows, State.find, held_eq, e], hy⟩
  obtain ⟨ap, gH⟩ := hy.apart e
  simp only
  step as ⟨a, ha⟩
  simp only [deref_val] at ha
  have fd : (stateOf y).find view.val (bytesOf M) = H.val[a.val]?.map gatherOf := by
    rw [State.find, held_eq, e, Option.map_some, Option.getD_some, find_place, ha]
  have keep {b : Bool} (hb : ((stateOf y).find view.val (bytesOf M)).filter (fun g => (g.kind k).done = some (certOf c)) = none) :
      (do let (_, bm1) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU64 m view H
          ok (false, ({ y with gathers := bm1 } : held.State))) ⦃ b z =>
        (b, stateOf z) = (stateOf y).knows view.val (bytesOf M) k (certOf c) ∧ StateGood O s z ⦄ := by
    obtain ⟨_, z, ez, hz⟩ := insert_eq m view H (hm ▸ ap.rises)
    rw [hm, show Maps.put (drop y.gathers.items view.val) view H = _ from put_drop _ view H, hy.rises.put_same e] at hz
    simp only [ez, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have : z = y.gathers := map_ext hz
    subst this
    exact ⟨by simp only [State.knows, hb], hy⟩
  simp only [lift, bind_tc_ok]
  split
  · have lt : a.val < H.val.length := by scalar_tac
    have hg := gH.2.2.2 _ (List.getElem_mem lt)
    obtain ⟨q, q1, q2, q3⟩ := hg.kind k
    rw [← from_bool] at q1
    simp only [at_vec' (List.getElem?_eq_getElem lt), at_vec' q1, bind_tc_ok]
    refine spec_bind (is_spec _ _) fun b hb => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      refine keep (b := false) ?_
      simp only [Bool.false_eq_true, false_iff] at hb
      simp [fd, lt, q2, kindOf, hb]
    · simp only [if_true, at_mut' (List.getElem?_eq_getElem lt), at_mut' q1, bind_tc_ok, uncurry_apply_pair]
      obtain ⟨b1, b2⟩ := hg.setKind k (v := H.val[a.val].kinds.set (core.convert.num.FromUsizeBool.from k) { q with unseen := none }) 
        (x := { q with unseen := none }) (by simp [from_bool]) q3
      obtain ⟨_, z, ez, hz⟩ := insert_eq m view (H.set a { H.val[a.val] with
        kinds := H.val[a.val].kinds.set (core.convert.num.FromUsizeBool.from k) { q with unseen := none } }) (hm ▸ ap.rises)
      simp only [ez, bind_tc_ok, uncurry_apply_pair, spec_ok]
      have ls := gH.set (List.getElem?_eq_getElem lt) b2 rfl
      refine ⟨?_, ap.back (by simpa using ls.1) (hm ▸ hz) hy.strikes⟩
      rw [hm, show Maps.put (drop y.gathers.items view.val) view _ = _ from put_drop _ view _] at hz
      have w := write_eq (z := { y with gathers := z }) e gH (List.getElem?_eq_getElem lt) b2 rfl (by simp) hz
      have t : ((gatherOf H.val[a.val]).kind k).done = some (certOf c) := by rw [q2]; exact hb.1 rfl
      simp only [State.knows, fd, List.getElem?_eq_getElem lt, Option.map_some, Option.filter_some, t, decide_true, if_true]
      rw [b1] at w
      rw [show (⟨((gatherOf H.val[a.val]).kind k).plain, some (certOf c), none⟩ : Kind) = kindOf { q with unseen := none } by
        simp [q2, kindOf, hb.1 rfl]]
      exact Prod.ext rfl (congrArg₂ State.mk w rfl)
  · simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    exact keep (b := false) (by rw [fd, List.getElem?_eq_none (by scalar_tac)]; rfl)

end Refine.ChainLocked.Holder
