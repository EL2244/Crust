import Refine.ChainLocked.Proof.Held.Calls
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

omit X in
/-- A gather that was taken out with its view and goes back changed is a write on the admitted state. -/
theorem put_back {s : Setting} {l : List (U64 × alloc.vec.Vec held.Gather)} (ap : Apart O s l) {view : U64} {H H' a g g'}
    (gH : ListGood O s H.val) (eg : H.val[a]? = some g) (hg : GatherGood O s g') (m : g'.message = g.message)
    (eH : H'.val = H.val.set a g') {z : held.State} (ez : z.gathers.items = Maps.put l view H') (hs : z.strikes.val.length = s.n) :
    StateGood O s z ∧ look z.gathers.items view.val = some H' ∧
      stateOf z = State.write ⟨entries gathersOf (Maps.put l view H), nats z.strikes.val⟩ view.val (gatherOf g') := by
  refine ⟨ap.back (eH ▸ (gH.set eg hg m).1) ez hs, by rw [ez, look_put]; simp, ?_⟩
  have := write_eq (y := ⟨⟨Maps.put l view H⟩, z.strikes⟩) (z := z) (view := view) (by rw [look_put]; simp) gH eg hg m eH
    (by rw [ez, put_put ap.rises])
  exact congrArg₂ State.mk this rfl

theorem hold_loop_spec (U : Under X.toFreshet O x.session.val.setting (scopeOf K x).s) (k : Bool) (votes : Slice (Usize × held.Held))
    (hv : ∀ v ∈ votes.val, v.1.val < (scopeOf K x).s.n ∧ HeldGood v.2) (H : alloc.vec.Vec held.Gather) (a : Usize) (g)
    (eg : H.val[a.val]? = some g) (hg : GatherGood O (scopeOf K x).s g) :
    held.Scope.hold_loop ⟨0#usize, votes.len⟩ x.session k votes (alloc.vec.Vec.new Usize) H a ⦃ r H' => ∃ g', H'.val = H.val.set a.val g' ∧
      (nats r.val, gatherOf g') = (votes.val.map fun v => (v.1.val, heldOf v.2)).foldl (fun (a : List ℕ × Gather) v =>
        let b := a.2.add (scopeOf K x) k v.1 v.2; (if b.1 then a.1 ++ [v.1] else a.1, b.2)) ([], gatherOf g) ∧
      GatherGood O (scopeOf K x).s g' ∧ g'.message = g.message ∧ (RowsCalm g → RowsCalm g') ∧ (SharesCalm g → SharesCalm g') ⦄ := by
  have la := (List.getElem?_eq_some_iff.1 eg).1
  unfold held.Scope.hold_loop
  refine index_loop _ (fun j (z : alloc.vec.Vec Usize × alloc.vec.Vec held.Gather) => z.1.val.length ≤ j ∧ ∃ g', z.2.val = H.val.set a.val g' ∧
      (nats z.1.val, gatherOf g') = ((votes.val.take j).map fun v => (v.1.val, heldOf v.2)).foldl (fun (a : List ℕ × Gather) v =>
        let b := a.2.add (scopeOf K x) k v.1 v.2; (if b.1 then a.1 ++ [v.1] else a.1, b.2)) ([], gatherOf g) ∧
      GatherGood O (scopeOf K x).s g' ∧ g'.message = g.message ∧ (RowsCalm g → RowsCalm g') ∧ (SharesCalm g → SharesCalm g'))
    _ _ _ _ (by simp) ⟨by simp, g, by simp [← (List.getElem?_eq_some_iff.1 eg).2], by simp [nats], hg, rfl, id, id⟩ ?_ ?_
  · rintro j it it' ⟨bad, Z⟩ hj ne ⟨lb, g1, z1, z2, z3, z4, z5, z6⟩
    dsimp only at lb z1 z2
    have hl : j.val < votes.val.length := by simpa using hj
    obtain ⟨⟨m, v⟩, ev⟩ : ∃ w, votes.val[j.val]? = some w := ⟨_, List.getElem?_eq_getElem hl⟩
    obtain ⟨v1, v2⟩ := hv _ (List.mem_of_getElem? ev)
    have e1 : Z.val[a.val]? = some g1 := by simp [z1, la]
    simp only [held.Scope.hold_loop.body, ne, bind_tc_ok, uncurry_apply_pair, at_mut e1, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      lift, at_slice ev]
    refine spec_bind (gather_add U g1 z3 k _ m (from_bool k) v1 v v2) fun ⟨b, g2⟩ ⟨a1, a2, a3, a4, a5⟩ => ?_
    have fold := congrArg (fun a : List ℕ × Gather => let b := a.2.add (scopeOf K x) k m.val (heldOf v)
      (if b.1 then a.1 ++ [m.val] else a.1, b.2)) z2
    simp only [← a1] at fold
    have tk : votes.val.take (j.val + 1) = votes.val.take j.val ++ [(m, v)] := by rw [List.take_add_one, ev]; rfl
    simp only [uncurry_apply_pair, tk, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil, ← fold]
    have : votes.val.length ≤ Usize.max := votes.property
    split
    · step as ⟨bad', hb⟩
      exact ⟨_, rfl, by simp [hb]; omega, g2, by simp [z1], by simp [hb, nats], rfl, a2, a3.trans z4, a4 ∘ z5, a5 ∘ z6⟩
    · exact (spec_ok _).2 ⟨_, rfl, Nat.le_succ_of_le lb, g2, by simp [z1], by simp [*], a2, a3.trans z4, a4 ∘ z5, a5 ∘ z6⟩
  · rintro it it' ⟨bad, Z⟩ ne ⟨-, hI⟩
    simp only [held.Scope.hold_loop.body, ne, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hI⟩

theorem hold_spec (G : Ground X S O K x i keys sign) (y) (hy : StateGood O (scopeOf K x).s y) (e) (he : NodeGood (scopeOf K x).s.n e)
    (p : chain_core.vote.Proposal) (head : Slice U8) (k : Bool) (hc : Calm y) (hv : p.view.val < 2 ^ 61) (hp : Small p.payload.val)
    (hh : Small head.val) (votes : Slice (Usize × held.Held)) (hw : ∀ v ∈ votes.val, v.1.val < (scopeOf K x).s.n ∧ HeldGood v.2) :
    held.Scope.hold i host x y keys e p head k votes ⦃ r z e' => StateGood O (scopeOf K x).s z ∧ NodeGood (scopeOf K x).s.n e' ∧
      (nats r.val, stateOf z, envOf e') = (stateOf y).hold S O (scopeOf K x) (envOf e) (toProposal p) (bytesOf head) k
        (votes.val.map fun v => (v.1.val, heldOf v.2)) ⦄ := by
  unfold held.Scope.hold held.Scope.message
  refine spec_bind (held_message G.under.wide x.domain p hp) fun M ⟨m1, m2⟩ => ?_
  have eM : message (scopeOf K x).d (toProposal p) = bytesOf M.deref := by rw [bytesOf, deref_val]; exact m1.symm
  have ev : ((toProposal p).view : ℕ) = p.view.val := rfl
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (gather_spec (C := scopeOf K x) y hy hc _ rfl G.under p.view M.deref (by simpa using m2)) fun ⟨o, z⟩ ⟨s1, s2⟩ => ?_
  rcases o with _ | ⟨H, a⟩
  · obtain ⟨s2, s3⟩ := s2
    have : z = y := by cases z; cases y; simp only at s1 s3; rw [map_ext s3, s1]
    subst this
    exact (spec_ok _).2 ⟨hy, he, by simp [State.hold, eM, ev, s2, nats]⟩
  obtain ⟨ap, gH, cH, g, eg, ad⟩ := s2
  have mg := List.mem_of_getElem? eg
  simp only [uncurry_apply_pair]
  refine spec_bind (hold_loop_spec G.under k votes hw H a g eg (gH.2.2.2 g mg)) fun ⟨bad, H'⟩ ⟨g', h1, h2, h3, h4, h5, h6⟩ => ?_
  obtain ⟨_, w, ew, hw⟩ := insert_eq z.gathers p.view H' ap.rises
  simp only [uncurry_apply_pair, ew, bind_tc_ok]
  obtain ⟨b1, b2, b3⟩ := put_back ap gH eg h3 h4 h1 (z := { z with gathers := w }) hw (s1 ▸ hy.strikes)
  refine spec_bind (form_spec G _ b1 e he p.view M.deref head hv hh fun L hL u hu => ?_) fun ⟨z', e'⟩ ⟨f1, f2, f3⟩ => (spec_ok _).2 ⟨f1, f2, ?_⟩
  · cases b2.symm.trans hL
    rcases List.mem_or_eq_of_mem_set (h1 ▸ hu) with hu | rfl
    · exact cH u hu
    · exact ⟨h5 (cH g mg).1, h6 (cH g mg).2⟩
  · rw [b3] at f3
    simp only [State.hold, eM, ev, ad, ← h2, f3, s1]

theorem passed_spec (G : Ground X S O K x i keys sign) (y) (hy : StateGood O (scopeOf K x).s y) (e) (he : NodeGood (scopeOf K x).s.n e)
    (p : chain_core.vote.Proposal) (head : Slice U8) (k : Bool) (hc : Calm y) (hv : p.view.val < 2 ^ 61) (hp : Small p.payload.val)
    (hh : Small head.val) (c) (opened) (gc : CertGood c) (go : ∀ o ∈ opened, OpenedGood (scopeOf K x).s.n o.2) :
    held.Scope.passed i host x y keys e p head k c opened ⦃ z e' => StateGood O (scopeOf K x).s z ∧ NodeGood (scopeOf K x).s.n e' ∧
      (stateOf z, envOf e') = (stateOf y).passed S O (scopeOf K x) (envOf e) (toProposal p) (bytesOf head) k (certOf c)
        (opened.map pairOf) ⦄ := by
  have fm : (scopeOf K x).forms = x.forms := rfl
  unfold held.Scope.passed held.Scope.message
  split
  swap
  · exact (spec_ok _).2 ⟨hy, he, by simp_all [State.passed]⟩
  have on : x.forms = true := ‹_›
  refine spec_bind (held_message G.under.wide x.domain p hp) fun M ⟨m1, m2⟩ => ?_
  have eM : message (scopeOf K x).d (toProposal p) = bytesOf M.deref := by rw [bytesOf, deref_val]; exact m1.symm
  have ev : ((toProposal p).view : ℕ) = p.view.val := rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : Node × chain_core.vote.Proposal => r.2 = p ∧ NodeGood (scopeOf K x).s.n r.1 ∧ envOf r.1 =
    { envOf e with notes := (opened.map pairOf).elim (envOf e).notes fun o =>
      (envOf e).notes.open p.view.val ⟨bytesOf M.deref, o.1, o.2⟩ }) ?_ fun ⟨e1, p1⟩ ⟨n0, n1, n2⟩ => ?_
  · rcases opened with _ | ⟨hd, o⟩
    · exact (spec_ok _).2 ⟨rfl, he, rfl⟩
    · simp only [uncurry_apply_pair, vec_clone, bind_tc_ok]
      refine spec_bind (host_open G.reads G.under.wide he p.view hv ⟨M, hd, o⟩ (go _ rfl)) fun e1 ⟨a, b⟩ => (spec_ok _).2 ⟨rfl, b, ?_⟩
      simp only [a, knownOf, pairOf, bytesOf, deref_val, Option.map_some, Option.elim_some]
  dsimp only at n0 n1 n2
  subst n0
  simp only [uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (gather_spec (C := scopeOf K x) y hy hc _ rfl G.under p1.view M.deref (by simpa using m2)) fun ⟨o, z⟩ ⟨s1, s2⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun w : held.State => StateGood O (scopeOf K x).s w ∧
    (∀ H ∈ look w.gathers.items p1.view.val, ∀ g ∈ H.val, RowsCalm g ∧ SharesCalm g) ∧ stateOf w =
      ((stateOf y).admit O (scopeOf K x) p1.view.val (bytesOf M.deref)).elim (stateOf y) fun u => u.1.write p1.view.val
        (u.2.set k { u.2.kind k with done := (u.2.kind k).done.or (some (certOf c)), unseen := none })) ?_ fun w ⟨w1, w2, w3⟩ => ?_
  · rcases o with _ | ⟨H, a⟩
    · obtain ⟨s2, s3⟩ := s2
      have : z = y := by cases z; cases y; simp only at s1 s3; rw [map_ext s3, s1]
      subst this
      refine (spec_ok _).2 ⟨hy, fun H hH g hg => ?_, by rw [s2]; rfl⟩
      have := hc _ (hy.rises.look_iff.1 hH) g hg
      exact ⟨this.1, this.2⟩
    obtain ⟨ap, gH, cH, g, eg, ad⟩ := s2
    have mg := List.mem_of_getElem? eg
    have la := (List.getElem?_eq_some_iff.1 eg).1
    have hg := gH.2.2.2 g mg
    obtain ⟨q, q1, q2, q3⟩ := hg.kind k
    rw [← from_bool] at q1
    have lk := (List.getElem?_eq_some_iff.1 q1).1
    set j := core.convert.num.FromUsizeBool.from k with hj
    have fin (H2 : alloc.vec.Vec held.Gather) (v : alloc.vec.Vec held.Kind) (d) (e2 : H2.val = H.val.set a.val { g with kinds := v })
        (ev : v.val = g.kinds.val.set j.val { q with done := d }) (ed : d = q.done.or (some c)) :
        (do let (g1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice held.Gather) H2 a
            let (k1, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice held.Kind) g1.kinds j
            let (_, bm) ← alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU64 z.gathers p1.view
              (back { g1 with kinds := back1 { k1 with unseen := none } })
            ok ({ z with gathers := bm } : held.State)) ⦃ w => StateGood O (scopeOf K x).s w ∧
          (∀ H ∈ look w.gathers.items p1.view.val, ∀ g ∈ H.val, RowsCalm g ∧ SharesCalm g) ∧ stateOf w =
          ((stateOf y).admit O (scopeOf K x) p1.view.val (bytesOf M.deref)).elim (stateOf y) fun u => u.1.write p1.view.val
            (u.2.set k { u.2.kind k with done := (u.2.kind k).done.or (some (certOf c)), unseen := none }) ⦄ := by
      have a1 : H2.val[a.val]? = some { g with kinds := v } := by simp [e2, la]
      have a2 : v.val[j.val]? = some { q with done := d } := by simp [ev, lk]
      obtain ⟨b1, b2⟩ := hg.setKind k (v := v.set j { q with done := d, unseen := none }) (x := { q with done := d, unseen := none })
        (by simp [ev, hj, from_bool]) ⟨q3.1, fun u hu => by
          rcases e : q.done with _ | t <;> simp only [ed, e, Option.none_or, Option.some_or, Option.mem_def, Option.some.injEq] at hu
          · exact hu ▸ gc
          · exact q3.2 u (hu ▸ e)⟩
      obtain ⟨_, w, ew, hw⟩ := insert_eq z.gathers p1.view (H2.set a { g with kinds := v.set j { q with done := d, unseen := none } }) ap.rises
      simp only [at_mut a1, at_mut a2, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
      obtain ⟨c1, c2, c3⟩ := put_back ap gH eg b2 rfl (by simp [e2]) (z := { z with gathers := w }) hw (s1 ▸ hy.strikes)
      refine ⟨c1, fun L hL u hu => ?_, ?_⟩
      · cases c2.symm.trans hL
        simp only [alloc.vec.Vec.set_val_eq, e2, List.set_set] at hu
        rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact cH u hu
        · exact cH g mg
      · rw [c3, b1]
        simp only [ad, Option.elim_some, q2, kindOf, s1, ed, Option.map_or, Option.map_some, Option.map_none]
    simp only [uncurry_apply_pair, at_vec eg, at_vec q1, bind_tc_ok]
    rcases ed : q.done with _ | t
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true, cert_clone, at_mut eg, at_mut q1, bind_tc_ok, uncurry_apply_pair]
      exact fin _ (g.kinds.set j { q with done := some c }) (some c) (alloc.vec.Vec.set_val_eq ..) (by simp) (by simp [ed])
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, bind_tc_ok]
      exact fin H g.kinds q.done (set_same eg) (set_same q1) (by simp [ed])
  simp only [State.passed, fm, on, Bool.true_eq_false, if_false, eM, ev, ← n2, ← w3]
  split
  · exact spec_mono (settle_spec G.reads G.under.wide w w1 e1 n1 p1.view hv) fun _ ⟨u, v, w⟩ => ⟨v, w, u⟩
  · exact form_spec G w w1 e1 n1 p1.view M.deref head hv hh w2

end Refine.ChainLocked.Holder
