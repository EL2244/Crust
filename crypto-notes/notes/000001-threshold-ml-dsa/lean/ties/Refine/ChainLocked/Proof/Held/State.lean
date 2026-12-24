import Refine.ChainLocked.Proof.Held.Gather
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)

theorem put_drop {K V κ} [Keyed K κ] [LinearOrder κ] (l : List (K × V)) (k : K) (v : V) :
    Maps.put (drop l (key k)) k v = Maps.put l k v := by
  simp only [Maps.put, drop, Maps.below, above, List.filter_filter]
  congr 1
  · exact List.filter_congr fun (x : K × V) _ => by by_cases h : key x.1 < key k <;> simp [h, ne_of_lt]
  · congr 1
    exact List.filter_congr fun (x : K × V) _ => by by_cases h : key k < key x.1 <;> simp [h, ne_of_gt]
theorem put_put {K V κ} [Keyed K κ] [LinearOrder κ] {l : List (K × V)} (h : Rises l) (k : K) (v w : V) :
    Maps.put (Maps.put l k v) k w = Maps.put l k w :=
  Rises.ext ((h.put _ _).put _ _) (h.put _ _) fun c => by simp only [look_put]; split_ifs <;> rfl
theorem drop_none {K V κ} [Keyed K κ] [LinearOrder κ] {l : List (K × V)} {c : κ} (h : look l c = none) : drop l c = l :=
  List.filter_eq_self.2 fun x hx => by simpa using look_eq_none.1 h x hx
theorem map_ext {K V} {a b : BTreeMap K V Global} (h : a.items = b.items) : a = b := by cases a; cases b; cases h; rfl
theorem remove_eq [Ext] {V} (m : BTreeMap U64 V Global) (k : U64) (h : Rises m.items) : ∃ z, BTreeMap.remove
    core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 core.cmp.OrdU64 m k = ok (look m.items k.val, z) ∧
      z.items = drop m.items k.val := by
  obtain ⟨⟨o, z⟩, e, rfl, hz⟩ := spec_imp_exists (remove_spec core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket U64)
    core.cmp.OrdU64 core.cmp.OrdU64 m k h)
  exact ⟨z, e, hz⟩
theorem insert_eq {V} (m : BTreeMap U64 V Global) (k : U64) (v : V) (h : Rises m.items) : ∃ o z, BTreeMap.insert
    core.core.clone.CloneGlobal core.cmp.OrdU64 m k v = ok (o, z) ∧ z.items = Maps.put m.items k v := by
  obtain ⟨⟨o, z⟩, e, -, hz⟩ := spec_imp_exists (insert_spec core.core.clone.CloneGlobal core.cmp.OrdU64 m k h v)
  exact ⟨o, z, e, hz⟩

variable [Lock] {O : Oracles} {s : Setting}
abbrev gathersOf (H : alloc.vec.Vec held.Gather) : List Gather := H.val.map gatherOf
def ListGood (O : Oracles) (s : Setting) (H : List held.Gather) : Prop :=
  H ≠ [] ∧ H.length ≤ 3 ∧ (H.map (·.message)).Nodup ∧ ∀ g ∈ H, GatherGood O s g
/-- The gathers with one view taken out. -/
structure Apart (O : Oracles) (s : Setting) (l : List (U64 × alloc.vec.Vec held.Gather)) : Prop where
  (rises : Rises l) (views : l.length < 32) (held : ∀ y ∈ l, ListGood O s y.2.val)

theorem _root_.Refine.ChainLocked.StateGood.apart {y} (h : StateGood O s y) {view : U64} {H} (e : look y.gathers.items view.val = some H) :
    Apart O s (drop y.gathers.items view.val) ∧ ListGood O s H.val := by
  refine ⟨⟨h.rises.drop _, ?_, fun z hz => h.held z (mem_drop.1 hz).1⟩, h.held (view, H) (h.rises.look_iff.1 e)⟩
  have := h.rises.length_drop view.val
  have := h.views
  simp only [e, Option.isSome_some, if_true] at *
  omega
theorem Apart.back {l} (h : Apart O s l) {view : U64} {H} (hH : ListGood O s H.val) {y : held.State}
    (e : y.gathers.items = Maps.put l view H) (hs : y.strikes.val.length = s.n) : StateGood O s y := by
  refine ⟨e ▸ h.rises.put _ _, ?_, hs, fun z hz => ?_⟩
  · rw [e, h.rises.length_put]; have := h.views; split_ifs <;> omega
  · rcases mem_put.1 (e ▸ hz) with rfl | hz
    · exact hH
    · exact h.held z hz.1
theorem ListGood.set {H : List held.Gather} (h : ListGood O s H) {a g z} (e : H[a]? = some g) (hz : GatherGood O s z)
    (m : z.message = g.message) : ListGood O s (H.set a z) ∧
      ((H.map gatherOf).map fun y => if y.message = (gatherOf z).message then gatherOf z else y) = (H.set a z).map gatherOf := by
  obtain ⟨la, e⟩ := List.getElem?_eq_some_iff.1 e
  have same : (H.set a z).map (·.message) = H.map (·.message) := by
    rw [List.map_set, m, ← e]; apply List.ext_getElem (by simp); intro k k1 k2
    by_cases c : a = k <;> simp [List.getElem_set, c]
  refine ⟨⟨by simpa using h.1, by simpa using h.2.1, same ▸ h.2.2.1, fun y hy => ?_⟩, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact h.2.2.2 y hy
    · exact hz
  · apply List.ext_getElem (by simp)
    intro k k1 k2
    have lk : k < H.length := by simpa using k2
    by_cases c : a = k
    · subst c; simp [gatherOf, e, m]
    · have : H[k].message.val ≠ z.message.val := fun q => c (by
        have := (List.Nodup.getElem_inj_iff h.2.2.1 (i := a) (j := k) (hi := by simpa) (hj := by simpa)).1
          (by simp only [List.getElem_map, e, ← m]; exact alloc.vec.Vec.ext _ _ q.symm)
        exact this)
      simp [List.getElem_set, c, gatherOf, this]
theorem find_place (H : List held.Gather) (M : List U8) :
    (H.map gatherOf).find? (·.message = bytes M) = H[H.findIdx (·.message.val = M)]?.map gatherOf := by
  induction H with
  | nil => rfl
  | cons g H ih =>
    by_cases c : g.message.val = M
    · simp [List.findIdx_cons, c, gatherOf]
    · simp [List.findIdx_cons, c, gatherOf] at ih ⊢; exact ih
theorem held_eq (y : held.State) (view : ℕ) : (stateOf y).held view = ((look y.gathers.items view).map gathersOf).getD [] := by
  rw [State.held, stateOf, listOf_eq, look_entries]
/-- A gather that goes back to its place is a write. -/
theorem write_eq {y z : held.State} {view : U64} {H H' a g g'} (e : look y.gathers.items view.val = some H) (hH : ListGood O s H.val)
    (ea : H.val[a]? = some g) (hg : GatherGood O s g') (m : g'.message = g.message) (eH : H'.val = H.val.set a g')
    (ez : z.gathers.items = Maps.put y.gathers.items view H') :
    (stateOf z).gathers = ((stateOf y).write view.val (gatherOf g')).gathers := by
  simp only [State.write, held_eq, e, Option.map_some, Option.getD_some, gathersOf, (hH.set ea hg m).2, ← eH]
  rw [stateOf, stateOf, listOf_eq, listOf_eq, ez, entries_put]

variable [X : Ext]
omit [Lock] in
theorem room_spec (y : held.State) (view : U64) (hr : Rises y.gathers.items) (hl : y.gathers.items.length ≤ 32) :
    held.State.room y view ⦃ b z => let full := 32 ≤ y.gathers.items.length ∧ look y.gathers.items view.val = none
      z.strikes = y.strikes ∧ (b = false ↔ full ∧ ∀ h ∈ y.gathers.items.head?, view.val ≤ h.1.val) ∧
        z.gathers.items = if b = true ∧ full then y.gathers.items.tail else y.gathers.items ⦄ := by
  have := usize_big
  unfold held.State.room held.VIEWS
  step as ⟨n, hn⟩
  split
  · have : ¬ 32 ≤ y.gathers.items.length := by scalar_tac
    simp [this]
  · have full : 32 ≤ y.gathers.items.length := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have : look y.gathers.items view.val ≠ none := by intro e; simp_all
      simp [this]
    · have no : look y.gathers.items view.val = none := by simp_all
      obtain ⟨h, t, e⟩ : ∃ h t, y.gathers.items = h :: t := List.exists_cons_of_length_pos (by omega)
      step as ⟨v, hv⟩
      rw [at_vec' (x := h.1) (by simp [hv, e]), bind_tc_ok]
      split
      · obtain ⟨m, em, hm⟩ := remove_eq y.gathers h.1 hr
        simp only [em, bind_tc_ok, uncurry_apply_pair, spec_ok]
        have lt : h.1.val < view.val := by scalar_tac
        have : drop (h :: t) h.1.val = t := by
          rw [drop, List.filter_cons_of_neg (by simp)]
          exact List.filter_eq_self.2 fun x hx => by simpa using ((rises_cons.1 (e ▸ hr)).1 x hx).ne'
        simp_all
      · have : view.val ≤ h.1.val := by scalar_tac
        simp_all

theorem gather_spec {C : Scope} (y : held.State) (hy : StateGood O C.s y) (hc : Calm y) (ss : session.Session)
    (hs : sessionOf ss = C.session) (U : Under X.toFreshet O ss.setting C.s) (view : U64) (M : Slice U8)
    (hM : M.val.length < 2 ^ 60 + 73) : held.State.gather y ss view M ⦃ o z => z.strikes = y.strikes ∧ match o with
      | none => (stateOf y).admit O C view.val (bytesOf M) = none ∧ z.gathers.items = y.gathers.items
      | some (H, a) => Apart O C.s z.gathers.items ∧ ListGood O C.s H.val ∧ (∀ g ∈ H.val, RowsCalm g ∧ SharesCalm g) ∧
        ∃ g, H.val[a.val]? = some g ∧ (stateOf y).admit O C view.val (bytesOf M) =
          some (⟨entries gathersOf (Maps.put z.gathers.items view H), nats y.strikes.val⟩, gatherOf g) ⦄ := by
  have := usize_big
  unfold held.State.gather
  refine spec_bind (room_spec y view hy.rises hy.views) fun ⟨b, z⟩ ⟨r1, r2, r3⟩ => ?_
  have full : (32 ≤ (stateOf y).gathers.length ∧ look (stateOf y).gathers view.val = none) ↔
      (32 ≤ y.gathers.items.length ∧ look y.gathers.items view.val = none) := by simp [stateOf, listOf_eq, look_entries]
  have hd : (∀ h ∈ (stateOf y).gathers.head?, view.val ≤ h.1) ↔ ∀ h ∈ y.gathers.items.head?, view.val ≤ h.1.val := by
    rw [stateOf, listOf]; cases y.gathers.items <;> simp
  simp only [uncurry_apply_pair, State.admit, full, hd, ← r2]
  cases b
  · exact (spec_ok _).2 ⟨r1, by simp, by simpa using r3⟩
  simp only [true_and] at r3
  have sub : z.gathers.items.Sublist y.gathers.items := by rw [r3]; split_ifs; exacts [List.tail_sublist _, .refl _]
  have rz := hy.rises.sublist sub
  have lz : look z.gathers.items view.val = look y.gathers.items view.val := by
    rw [r3]; split_ifs with f
    · rw [f.2]; exact look_eq_none.2 fun x hx => look_eq_none.1 f.2 x (List.mem_of_mem_tail hx)
    · rfl
  have base (H) : Maps.put (if 32 ≤ y.gathers.items.length ∧ look y.gathers.items view.val = none then (stateOf y).gathers.tail
      else (stateOf y).gathers) view.val (gathersOf H) = entries gathersOf (Maps.put (drop z.gathers.items view.val) view H) := by
    rw [show Maps.put (drop z.gathers.items view.val) view H = _ from put_drop _ view H, entries_put, r3]
    by_cases f : 32 ≤ y.gathers.items.length ∧ look y.gathers.items view.val = none
    · rw [if_pos f, if_pos f]; simp [stateOf, listOf, entries]
    · rw [if_neg f, if_neg f]; rfl
  have apart : Apart O C.s (drop z.gathers.items view.val) := by
    refine ⟨rz.drop _, ?_, fun w hw => hy.held w (sub.subset (mem_drop.1 hw).1)⟩
    have := rz.length_drop view.val
    have := hy.views
    rw [lz] at *
    have l3 := congrArg List.length r3
    rcases e : look y.gathers.items view.val with _ | H <;> simp only [e] at * <;> split_ifs at l3 <;> simp at * <;> omega
  simp only [if_true]
  step as ⟨o, m, ho, hm⟩
  obtain ⟨H, eH, gH, cH⟩ : ∃ H, core.option.Option.unwrap_or_default (alloc.vec.Vec.Insts.CoreDefaultDefault held.Gather) o = ok H ∧
      (stateOf y).held view.val = gathersOf H ∧ (H.val = [] ∨ ListGood O C.s H.val ∧ ∀ g ∈ H.val, RowsCalm g ∧ SharesCalm g) := by
    rw [held_eq, ← lz, show view.val = key view from rfl, ← ho]
    rcases o with _ | H
    · exact ⟨alloc.vec.Vec.new _, rfl, rfl, .inl rfl⟩
    · have mem := sub.subset (rz.look_iff.1 ho.symm)
      exact ⟨H, rfl, rfl, .inr ⟨hy.held _ mem, fun g hg => ⟨(hc _ mem g hg).1, (hc _ mem g hg).2⟩⟩⟩
  rw [eH, bind_tc_ok]
  step as ⟨a, ha⟩
  simp only [deref_val] at ha
  have fd : (stateOf y).find view.val (bytesOf M) = H.val[a.val]?.map gatherOf := by rw [State.find, gH, find_place, ha]
  have la : a.val ≤ H.val.length := ha ▸ List.findIdx_le_length
  simp only [fd, gH, Bool.true_eq_false, if_false]
  split
  · have ea : a.val = H.val.length := by scalar_tac
    unfold held.PROPOSALS
    step as ⟨two, h2⟩
    step as ⟨H2, e2⟩
    refine spec_bind (gather_new ss hs U M hM) fun g ⟨g1, g2, g3, g4, g5⟩ => ?_
    have l2 : H2.val.length ≤ 2 := by simp [e2, h2]
    step as ⟨H3, e3⟩
    have no : ∀ w ∈ H.val, w.message.val ≠ M.val := by simpa using List.findIdx_eq_length.1 (ha.symm.trans ea)
    have s2 : H2.val.Sublist H.val := e2 ▸ List.take_sublist _ _
    refine ⟨r1, hm ▸ apart, ⟨by simp [e3], by simp [e3]; omega, ?_, fun w hw => ?_⟩, fun w hw => ?_, g, by simp [e3], ?_⟩
    · rw [e3, List.map_append, List.nodup_append]
      refine ⟨cH.elim (fun e => by rw [e] at s2; simp [List.sublist_nil.1 s2]) fun h => h.1.2.2.1.sublist (s2.map _), by simp, ?_⟩
      intro u hu w hw e
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      cases List.mem_singleton.1 hw
      exact no u' (s2.subset hu') (by rw [e, g5])
    · rcases List.mem_append.1 (e3 ▸ hw) with hw | hw
      · exact cH.elim (fun e => by have := s2.subset hw; simp [e] at this) fun h => h.1.2.2.2 w (s2.subset hw)
      · exact List.mem_singleton.1 hw ▸ g2
    · rcases List.mem_append.1 (e3 ▸ hw) with hw | hw
      · exact cH.elim (fun e => by have := s2.subset hw; simp [e] at this) fun h => h.2 w (s2.subset hw)
      · exact List.mem_singleton.1 hw ▸ ⟨g3, g4⟩
    · rw [hm, show key view = view.val from rfl, ← base]
      simp [ea, g1, gathersOf, e3, e2, h2, List.map_take, stateOf]
  · have lt : a.val < H.val.length := by scalar_tac
    have good := cH.resolve_left fun e => by simp [e] at lt
    refine (spec_ok _).2 ⟨r1, hm ▸ apart, good.1, good.2, _, List.getElem?_eq_getElem lt, ?_⟩
    rw [hm, show key view = view.val from rfl, ← base]
    simp [lt, stateOf]

end Refine.ChainLocked.Holder
