import Refine.ChainLocked.Proof.Held.Make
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

variable [Lock] {O : Oracles} {S : Suite} {K : Committee} [X : Ext] {x : held.Scope} {κ : Type} {i : ext.Keys κ} {keys : κ}
  {sign : Bytes → Option Bytes}

theorem settle_spec (hR : Reads) (hw : Wide) {s : Setting} (y) (hy : StateGood O s y) (e) (he : NodeGood s.n e) (view : U64)
    (hv : view.val < 2 ^ 61) : held.State.settle host y e view ⦃ z e' =>
      (stateOf z, envOf e') = (stateOf y).settle (envOf e) view.val ∧ StateGood O s z ∧ NodeGood s.n e' ⦄ := by
  have := usize_big
  have := hy.views
  unfold held.State.settle
  refine spec_bind (keep_spec y.gathers view none hy.rises (by omega)) fun m hm => ?_
  refine spec_bind (host_settle hR hw he view hv) fun e' ⟨e1, e2⟩ => (spec_ok _).2 ⟨?_, ⟨?_, ?_, hy.strikes, fun w hw => ?_⟩, e2⟩
  · have : m.items = y.gathers.items.filter fun w => decide (view.val ≤ w.1.val) := by rw [hm]; simp [Inside]
    simp only [State.settle, e1, stateOf, listOf_eq, this]
    rw [entries_filter _ _ fun k => decide (view.val ≤ k)]
  · exact hm ▸ hy.rises.filter _
  · exact le_trans (hm ▸ List.length_filter_le _ _) hy.views
  · exact hy.held w (List.mem_of_mem_filter (hm ▸ hw))

theorem form_spec (G : Ground X S O K x i keys sign) (y) (hy : StateGood O (scopeOf K x).s y) (e) (he : NodeGood (scopeOf K x).s.n e)
    (view : U64) (M head : Slice U8) (hv : view.val < 2 ^ 61) (hh : Small head.val)
    (hc : ∀ H ∈ look y.gathers.items view.val, ∀ g ∈ H.val, RowsCalm g ∧ SharesCalm g) :
    held.Scope.form i host x y keys e view M head ⦃ z e' => StateGood O (scopeOf K x).s z ∧ NodeGood (scopeOf K x).s.n e' ∧
      (stateOf z, envOf e') = (stateOf y).form S O (scopeOf K x) (envOf e) view.val (bytesOf M) (bytesOf head) ⦄ := by
  have fm : (scopeOf K x).forms = x.forms := rfl
  unfold held.Scope.form
  split
  swap
  · exact (spec_ok _).2 ⟨hy, he, by simp_all [State.form]⟩
  have on : x.forms = true := ‹_›
  obtain ⟨m, em, hm⟩ := remove_eq y.gathers view hy.rises
  simp only [em, bind_tc_ok, uncurry_apply_pair]
  rcases eH : look y.gathers.items view.val with _ | H
  · have : m = y.gathers := map_ext (hm.trans (drop_none eH))
    subst this
    exact (spec_ok _).2 ⟨hy, he, by simp [State.form, State.find, held_eq, eH]⟩
  obtain ⟨ap, gH⟩ := hy.apart eH
  simp only
  step as ⟨a, ha⟩
  simp only [deref_val] at ha
  have fd : (stateOf y).find view.val (bytesOf M) = H.val[a.val]?.map gatherOf := by
    rw [State.find, held_eq, eH, Option.map_some, Option.getD_some, find_place, ha]
  split
  swap
  · obtain ⟨_, z, ez, hz⟩ := insert_eq m view H (hm ▸ ap.rises)
    rw [hm, show Maps.put (drop y.gathers.items view.val) view H = _ from put_drop _ view H, hy.rises.put_same eH] at hz
    simp only [ez, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
    have : z = y.gathers := map_ext hz
    subst this
    exact ⟨hy, he, by simp only [State.form, fd, List.getElem?_eq_none (show H.val.length ≤ a.val by scalar_tac)]; rfl⟩
  have lt : a.val < H.val.length := by scalar_tac
  obtain ⟨g, eg⟩ : ∃ g, H.val[a.val]? = some g := ⟨_, List.getElem?_eq_getElem lt⟩
  have mg := List.mem_of_getElem? eg
  obtain ⟨c1, c2⟩ := hc H eH g mg
  have ls : y.strikes.deref.val.length = (scopeOf K x).s.n := by simpa using hy.strikes
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U32 × Node × alloc.vec.Vec held.Gather × Bool => ∃ g2, r.2.2.1.val = H.val.set a.val g2 ∧
    r.2.2.2 = ((gatherOf g2).kind true).done.isSome ∧ WorkGood O (scopeOf K x).s g g2 r.1.slice r.2.1 ∧
    Work.make S O (scopeOf K x) (Work.make S O (scopeOf K x) ⟨gatherOf g, (stateOf y).strikes, envOf e⟩ view.val
      (order (stateOf y).strikes) (bytesOf head) false) view.val (order (stateOf y).strikes) (bytesOf head) true =
        workOf g2 r.1.slice r.2.1) ?_ fun ⟨l2, e2, H2, last⟩ ⟨g2, h2, hl, b2, wk⟩ => ?_
  · refine spec_bind (order_spec y.strikes.deref (ls ▸ G.under.setting.ok.2)) fun o ho => ?_
    simp only [at_mut' eg, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (make_spec G g y.strikes.slice e view head o.deref false 0#usize rfl ⟨gH.2.2.2 g mg, rfl, hy.strikes, he⟩ c1 hv hh)
      fun ⟨g1, l1, e1⟩ ⟨a1, a2, a3⟩ => ?_
    dsimp only at a1 a2 a3
    have eg1 : (H.set a g1).val[a.val]? = some g1 := by simp [lt]
    simp only [at_mut' eg1, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (make_spec G g1 l1 e1 view head o.deref true 1#usize rfl ⟨a2.gather, rfl, a2.strikes, a2.node⟩
      (by simp only [if_true, SharesCalm, a3 rfl]; exact c2) hv hh) fun ⟨g2, l2, e2⟩ ⟨b1, b2, _⟩ => ?_
    dsimp only at b1 b2
    have eg2 : ((H.set a g1).set a g2).val[a.val]? = some g2 := by simp [lt]
    obtain ⟨q, q1, q2, -⟩ := b2.gather.kind true
    simp only [at_vec' eg2, at_vec' (i := 1#usize) q1, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨g2, by simp, by simp [q2, kindOf], ⟨b2.gather, b2.message.trans a2.message, b2.strikes, b2.node⟩, ?_⟩
    simp only [deref_val] at ho a1 b1
    exact (show workOf g2 l2 e2 = _ by rw [b1, a1, ho]; rfl).symm
  dsimp only at h2 hl b2 wk
  obtain ⟨_, z, ez, hz⟩ := insert_eq m view H2 (hm ▸ ap.rises)
  simp only [ez, bind_tc_ok, uncurry_apply_pair]
  have good : StateGood O (scopeOf K x).s ⟨z, l2⟩ := ap.back (h2 ▸ (gH.set eg b2.gather b2.message).1) (hm ▸ hz) b2.strikes
  rw [hm, show Maps.put (drop y.gathers.items view.val) view _ = _ from put_drop _ view _] at hz
  have w := write_eq (z := ⟨z, l2⟩) eH gH eg b2.gather b2.message h2 hz
  have st : ({ (stateOf y).write view.val (gatherOf g2) with strikes := nats l2.slice.val } : State) = stateOf ⟨z, l2⟩ :=
    congrArg₂ State.mk w.symm rfl
  simp only [State.form, fd, eg, fm, on, Option.map_some, Option.filter_some, if_true, wk]
  simp only [workOf, st, ← hl]
  split
  · exact spec_mono (settle_spec G.reads G.under.wide _ good e2 b2.node view hv) fun _ ⟨u, v, w⟩ => ⟨v, w, u⟩
  · exact (spec_ok _).2 ⟨good, b2.node, rfl⟩

end Refine.ChainLocked.Holder
