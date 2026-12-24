import Refine.GyreHelpedBatch.Statement.Pack
import Refine.GyreHelpedBatch.Statement.Prepare
import Refine.GyreHelpedBatch.Proof.Circuit.Hands
import Refine.GyreHelpedBatch.Proof.EngineWire
/-! # The calls of the preparer -/
noncomputable section
namespace Refine.GyreHelpedBatch.Preparing
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open prepare (Preparer)
open List (ofFn)
open Aeneas.Std.WP

theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all [bind_tc_ok]
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem mapM_ok {α β : Type} {f : α → Result β} : ∀ {l : List α} {r}, l.mapM f = ok r → List.Forall₂ (fun a b => f a = ok b) l r
  | [], _, h => by cases ok_inj h; exact .nil
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, e, h⟩ := bind_ok h
    obtain ⟨r, e', h⟩ := bind_ok h
    cases ok_inj h
    exact .cons e (mapM_ok e')
theorem eq_ok {α : Type} {x : Result α} {y} (h : x ⦃ r => r = y ⦄) : x = ok y := let ⟨_, e, h⟩ := spec_imp_exists h; h ▸ e
theorem vec_eq {α : Type} {u v : alloc.vec.Vec α} (h : u.val = v.val) : u = v := alloc.vec.Vec.ext _ _ h
theorem asVec_val {α : Type} {l : List α} {v} (e : asVec l = ok v) : v.val = l := by
  unfold asVec at e
  split at e
  · cases ok_inj e; simp
  · simp at e
theorem keys_clone (v : alloc.vec.Vec (Array U8 32#usize)) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 32#usize core.clone.CloneU8).clone)
    (s := v.slice) fun x _ => array_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

variable [Streams]
theorem for_key_eq (p k task seed B) : Preparer.for_key p k task seed B = if Suits p k ∧ B.val ≤ 70 then (do
    let o ← pack.Geometry.new p.helpers p.corrupt p.lanes
    match o with
    | none => ok none
    | some geo => do
      let r ← prepare.Preparer.for_key_loop ⟨0#usize, B⟩ p.rho p.t p.t1 p.pk p.stock p.kid p.holders p.threshold
        p.helpers p.corrupt p.lanes p.level p.t_hat p.t0_hat k.me geo (alloc.vec.Vec.with_capacity _ B)
      let m ← shows.Many.of attempts r.2
      let x ← engine.Helper.new groupsOf r.1 k.me k.peers k.kid task seed m
      ok (some (Preparer.mk r.1 x k))) else ok none := by
  unfold Preparer.for_key Suits
  simp only [helper_serves, bind_tc_ok, keys_clone]
  have most : prepare.MOST_GROUPS.val = 70 := by simp [prepare.MOST_GROUPS]
  by_cases a : Pinned k.kid k.pin p <;> by_cases c : k.me.val < p.helpers.val <;> by_cases d : B.val ≤ 70 <;>
    simp [a, c, d, most, Nat.not_le.2, Nat.not_lt.1, Nat.not_lt.2, Nat.not_le.1]
  refine congrArg _ (funext fun o => ?_)
  cases o <;> simp
  exact congrArg _ (funext fun ⟨_, _⟩ => rfl)
omit [Streams] in
theorem parts_eq {geo : pack.Geometry} {p : key.Public} {k : key.HelperKey} (B : Usize) {row a parts}
    (er : geo.to_points.index_usize k.me = ok row) (ea : circuit.Attempts.for_key ⟨row⟩ p = ok a) (hp : parts.val = List.replicate B.val a) :
    prepare.Preparer.for_key_loop ⟨0#usize, B⟩ p.rho p.t p.t1 p.pk p.stock p.kid p.holders p.threshold
        p.helpers p.corrupt p.lanes p.level p.t_hat p.t0_hat k.me geo (alloc.vec.Vec.with_capacity _ B) = ok (geo, parts) := by
  refine eq_ok (spec_mono (P₀ := fun v => v.1 = geo ∧ v.2.val = List.replicate B.val a) ?_ fun v hv => Prod.ext hv.1 (vec_eq (hv.2.trans hp.symm)))
  unfold prepare.Preparer.for_key_loop
  refine index_loop _ (fun i v => v.val = List.replicate i a) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e h
    simp only [prepare.Preparer.for_key_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, er, vec_clone32, shows.View.of, ea]
    have : v.val.length < Usize.max := by rw [h, List.length_replicate]; scalar_tac
    step as ⟨u, hu⟩
    exact ⟨_, rfl, by rw [hu, h, List.replicate_succ']⟩
  · intro it it' v e h
    simp only [prepare.Preparer.for_key_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
omit [Streams] in
theorem loop_geo {geo : pack.Geometry} {p : key.Public} {k : key.HelperKey} {it v r}
    (e : prepare.Preparer.for_key_loop it p.rho p.t p.t1 p.pk p.stock p.kid p.holders p.threshold
        p.helpers p.corrupt p.lanes p.level p.t_hat p.t0_hat k.me geo v = ok r) : geo = r.1 := by
  refine (Attempt.If.loop _ (fun _ => True) (fun r : pack.Geometry × _ => geo = r.1) (fun ⟨it, v⟩ _ => ?_) _ trivial).out e
  unfold prepare.Preparer.for_key_loop.body
  refine .skip fun ⟨o, _⟩ => ?_
  cases o
  · exact .done rfl
  · exact .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .done trivial
theorem made {geo p k task seed} {B : Usize} {x} (s : Suits p k) (eg : pack.Geometry.new p.helpers p.corrupt p.lanes = ok (some geo))
    (h : makeHelper geo p k B.val task seed = ok x) : Preparer.for_key p k task seed B = ok (if B.val ≤ 70 then some ⟨geo, x, k⟩ else none) := by
  by_cases few : B.val ≤ 70
  swap
  · rw [for_key_eq, if_neg fun c => few c.2, if_neg few]
  rw [if_pos few]
  unfold makeHelper at h
  obtain ⟨view, ev, h⟩ := bind_ok h
  obtain ⟨row, er, ev⟩ := bind_ok ev
  cases ok_inj ev
  obtain ⟨a, ea, h⟩ := bind_ok h
  obtain ⟨m, em, h⟩ := bind_ok h
  obtain ⟨parts, ep, em⟩ := bind_ok em
  have hp := asVec_val ep
  rw [for_key_eq, if_pos ⟨s, few⟩, eg, bind_tc_ok]
  dsimp only
  rw [parts_eq B er ea hp, bind_tc_ok, em, bind_tc_ok, s.1.1, h, bind_tc_ok]

omit [Streams] in
theorem outputs_spec (m : Groups) {gs : List circuit.Ready} (h : List.Forall₂ (fun a g => ∃ a', a.ready = ok (g, a')) m.parts.val gs) :
    prepare.outputs m ⦃ r _ => r.val = gs ⦄ := by
  have len := h.length_eq
  have run : prepare.outputs_loop ⟨0#usize, m.parts.len⟩ m.parts (alloc.vec.Vec.with_capacity _ m.parts.len) ⦃ r => r.2.val = gs ⦄ := by
    unfold prepare.outputs_loop
    refine index_loop _ (fun i r => r.1.val.length = gs.length ∧ r.1.val.drop i = m.parts.val.drop i ∧ r.2.val = gs.take i) _ _ _ _
      (by simp) ⟨len, rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨v, g⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hi : i.val < m.parts.val.length := by simpa using hi
      have same : v.val[i.val]'(by omega) = m.parts.val[i.val] := by
        have := congrArg (·[0]?) h2
        simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i.val < v.val.length by omega)] using this
      obtain ⟨a', ea⟩ := List.Forall₂.get h hi (by omega)
      simp only [prepare.outputs_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨a, back, ha, hb⟩
      have ha : a = m.parts.val[i.val] := by rw [ha, ← same]
      rw [ha, show m.parts.val[i.val].ready = _ from ea, bind_tc_ok]
      have : g.val.length < Usize.max := by rw [h3, List.length_take]; have := m.parts.property; scalar_tac
      step as ⟨u, hu⟩
      refine ⟨_, rfl, by simp [hb, h1], ?_, ?_⟩
      · have := congrArg (List.drop 1) h2
        simp only [List.drop_drop] at this
        simp only [hb, alloc.vec.Vec.set_val_eq]
        rw [List.drop_set_of_lt (by omega), this]
      · rw [hu, h3, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    · rintro it it' ⟨v, g⟩ e ⟨-, -, h3⟩
      simp only [prepare.outputs_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [show g.val = _ from h3, List.take_of_length_le (by simp [← len])]⟩
  unfold prepare.outputs
  step with run as ⟨v, g, hg⟩
  exact hg
omit [Streams] in
/-- The sender's call, on what the helper lends. -/
theorem sender_eq (x : Preparer) (p : key.Public) : x.sender p = (do
    let r ← x.engine.program_mut groupsOf
    match r.1 with
    | none => ok none
    | some m => do
      let g ← prepare.outputs m
      let v ← prepare.public_part g.1.deref
      let s ← hand_off.Sender.new p x.key x.engine.kid x.engine.rid x.engine.shape g.1
      ok (s.map (·, v))) := by
  unfold Preparer.sender
  simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok]
  refine congrArg _ (funext fun ⟨o, _⟩ => ?_)
  cases o with
  | none => rfl
  | some m =>
    show prepare.outputs m >>= _ = prepare.outputs m >>= _
    refine congrArg _ (funext fun g => ?_)
    obtain ⟨g, _⟩ := g
    show prepare.public_part g.deref >>= _ = prepare.public_part g.deref >>= _
    refine congrArg _ (funext fun v => congrArg _ (funext fun s => ?_))
    cases s <;> simp
omit [Streams] in
/-- On outputs that the groups give, a sender that the call returns is that of Sender::new. -/
theorem sender_of {x : Preparer} {p r m back} {gs : alloc.vec.Vec circuit.Ready} (el : x.engine.program_mut groupsOf = ok (some m, back))
    (h : List.Forall₂ (fun a g => ∃ a', a.ready = ok (g, a')) m.parts.val gs.val) (e : x.sender p = ok r) :
    hand_off.Sender.new p x.key x.engine.kid x.engine.rid x.engine.shape gs = ok (r.map (·.1)) := by
  obtain ⟨⟨g, m'⟩, eg, hg⟩ := spec_imp_exists (outputs_spec m h)
  obtain rfl : g = gs := vec_eq hg
  rw [sender_eq, el, bind_tc_ok] at e
  dsimp only at e
  rw [eg, bind_tc_ok] at e
  obtain ⟨v, -, e⟩ := bind_ok e
  obtain ⟨s, es, e⟩ := bind_ok e
  cases ok_inj e
  rw [es]; cases s <;> rfl
omit [Streams] in
theorem new_fields {p k kid rid shape gs s} (e : hand_off.Sender.new p k kid rid shape gs = ok (some s)) :
    s.key = k ∧ s.kid = kid ∧ s.rid = rid ∧ Pinned k.kid k.pin p := by
  have own : Pinned k.kid k.pin p := by
    by_contra c
    have := new_other p k kid rid shape gs c
    rw [e, spec_ok] at this; cases this
  unfold hand_off.Sender.new at e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  split at e <;> cases ok_inj e
  exact ⟨rfl, rfl, rfl, own⟩
omit [Streams] in
theorem ownKey_of (hG : Guards) : OwnKey := by
  intro W X
  refine ⟨fun p k task seed B => ⟨fun n => by rw [for_key_eq, if_neg fun c => n.elim (· c.1) (Nat.not_lt.2 c.2)], fun x e => ?_⟩, fun x => ⟨rfl, rfl, fun b => ?_, fun p s v e => ?_⟩⟩
  · rw [for_key_eq] at e
    split at e
    · obtain ⟨_ | geo, eg, e⟩ := bind_ok e
      · cases ok_inj e
      obtain ⟨r, er, e⟩ := bind_ok e
      obtain ⟨m, -, e⟩ := bind_ok e
      obtain ⟨y, ey, e⟩ := bind_ok e
      cases ok_inj e
      exact ⟨rfl, by rw [eg, loop_geo er], m, ey⟩
    · cases ok_inj e
  · unfold Preparer.round
    exact congrArg _ (funext fun ⟨_, _⟩ => rfl)
  · obtain ⟨⟨lent, back⟩, el, hl⟩ := spec_imp_exists (hG W groupsOf x.engine).1
    rw [sender_eq, el, bind_tc_ok] at e
    obtain _ | m := lent
    · cases ok_inj e
    have ps : x.engine.step = .Passed := by
      by_contra c
      cases ((if_neg c).mp hl).1
    obtain ⟨g, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_ | s', es, e⟩ := bind_ok e <;> cases ok_inj e
    obtain ⟨a, b, c, d⟩ := new_fields es
    exact ⟨a, b, c, ps, d⟩
omit [Streams] in
theorem asCaller : AsCaller := by
  intro W X p k
  refine ⟨fun geo task seed B x s g h => made s g h, fun task seed B n h => ?_, fun geo x r e => ⟨fun s x' h => ?_, fun s h => ?_⟩⟩
  · unfold Play.begin at h
    obtain ⟨geo, eg, h⟩ := bind_ok h
    obtain ⟨_ | g, eg, en⟩ := bind_ok eg
    · simp [Play.need] at en
    cases ok_inj en
    obtain ⟨row, er, h⟩ := bind_ok h
    obtain ⟨view, ev, h⟩ := bind_ok h
    obtain ⟨a, ea, h⟩ := bind_ok h
    obtain ⟨parts, ep, h⟩ := bind_ok h
    obtain ⟨m, em, h⟩ := bind_ok h
    obtain ⟨x, ex, h⟩ := bind_ok h
    cases ok_inj h
    refine ⟨rfl, rfl, rfl, fun s => made s eg ?_⟩
    simp only [makeHelper, er, ev, ea, show asVec _ = _ from ep, em, bind_tc_ok]
    exact ex
  · unfold makeSender at h
    obtain ⟨⟨lent, back⟩, el, h⟩ := bind_ok h
    obtain _ | m := lent
    · rw [sender_eq, show (Preparer.mk geo x k).engine.program_mut groupsOf = _ from el, bind_tc_ok] at e
      cases ok_inj e; cases ok_inj h; rfl
    obtain ⟨l, hl, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨gs, eg, h⟩ := bind_ok h
    simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok] at h
    obtain ⟨s', es, h⟩ := bind_ok h
    cases ok_inj h
    have := sender_of (x := ⟨geo, x, k⟩) el (gs := gs) (by
      rw [asVec_val eg, List.forall₂_map_right_iff]; exact (mapM_ok hl).imp fun a b e => ⟨b.2, e⟩) e
    exact ok_inj (this.symm.trans es)
  · unfold Play.Node.sends at h
    obtain ⟨⟨lent, back⟩, el, h⟩ := bind_ok h
    obtain _ | m := lent
    · rw [sender_eq, show (Preparer.mk geo x k).engine.program_mut groupsOf = _ from el, bind_tc_ok] at e
      cases ok_inj e; cases ok_inj h; rfl
    obtain ⟨gs, eg, h⟩ := bind_ok h
    obtain ⟨l, hl, eg⟩ := bind_ok eg
    simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok] at h
    obtain ⟨s', es, h⟩ := bind_ok h
    obtain ⟨o, eo, es⟩ := bind_ok es
    cases ok_inj h
    have := sender_of (x := ⟨geo, x, k⟩) el (gs := gs) (by
      rw [asVec_val (show asVec _ = _ from eg)]
      exact (mapM_ok hl).imp fun a b e => by
        obtain ⟨⟨g, a'⟩, c, e⟩ := bind_ok (show a.ready >>= (fun r => ok r.1) = ok b from e)
        cases ok_inj e; exact ⟨_, c⟩) e
    obtain rfl : r.map (·.1) = o := ok_inj (this.symm.trans eo)
    cases c : r.map (·.1) <;> rw [c] at es
    · simp [Play.need] at es
    · cases ok_inj es; rfl

omit [Streams] in
theorem public_spec [Wide] {κ : ℕ} (hκ : κ ≤ 128) (gs : Slice circuit.Ready) {G : List (Ready κ)} (h : List.Forall₂ IsReady gs.val G)
    (hB : G.length < 2 ^ 32) : prepare.public_part gs ⦃ v => Sent v (G.flatMap (·.shown)) ⦄ := by
  have len := h.length_eq
  have big := Wide.max
  unfold prepare.public_part prepare.public_part_loop
  refine index_loop _ (fun i v => bytes v.val = (G.take i).flatMap (·.shown) ∧ v.val.length ≤ i * 400000) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < gs.val.length := by simpa using hi
    simp only [prepare.public_part_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    have hr : IsReady r (G[i.val]'(by omega)) := by
      have := List.Forall₂.get h hi (by omega)
      rw [hr]; exact this
    step with Hand.shown_spec hr (by omega) as ⟨b, hb⟩
    have lb : b.val.length ≤ 400000 := by rw [← bytes_length, hb, Ready.shown, Hand.shownBytes_length]; omega
    step with extend_spec v b.deref (by rw [deref_val]; omega) as ⟨u, hu⟩
    refine ⟨_, rfl, ?_, by rw [hu, List.length_append, deref_val]; omega⟩
    rw [hu, bytes_append, deref_val, h1, hb, List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatMap_append]; simp
  · rintro it it' v e ⟨h1, -⟩
    simp only [prepare.public_part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [Sent, h1, List.take_of_length_le (by simp [← len])]⟩
omit [Streams] in
theorem suits {P : Setting} {p k} {y : HelperKey P} (hp : IsPublic p P) (hk : IsHelperKey k y) : Suits p k :=
  ⟨hk.pin.serves hp hk.kid, by rw [hk.me, hp.sizes.2.2.1]; exact y.me.2⟩
omit [Streams] in
theorem prepared_of (hK : Packs) (hP : Prepares) (hF : Follows) (hG : Guards) : Prepared := by
  intro W X O hX P p hp k y hk B task seed w
  have serves := suits hp hk
  by_cases few : B.val ≤ 70
  swap
  · refine ⟨fun _ _ => False, ?_, fun _ _ => False.elim⟩
    rw [for_key_eq, if_neg fun c => few c.2]
    exact (spec_ok _).2 (.inr (Nat.not_le.1 few))
  have hB : B.val < 2 ^ 32 := by omega
  obtain ⟨og, eg, hg⟩ := spec_imp_exists ((hK W).1 p.helpers p.corrupt p.lanes)
  obtain ⟨-, -, z1, z2, z3, -⟩ := hp.sizes
  rw [z1, z2, z3] at hg
  obtain _ | geo := og
  · refine ⟨fun _ _ => False, ?_, fun _ _ => False.elim⟩
    rw [for_key_eq, if_pos ⟨serves, few⟩, eg, bind_tc_ok]
    exact (spec_ok _).2 (.inl hg)
  have hg : IsGeometry geo ⟨P.m, P.h, P.k⟩ := hg
  obtain ⟨k1, k2, -⟩ := hg.valid.bounds
  have lp : geo.to_points.val.length = P.m := by simpa using hg.toPoints.length_eq
  have me : k.me.val < geo.to_points.val.length := by rw [lp, hk.me]; exact y.me.2
  have hv : IsView P.k ⟨geo.to_points.val[k.me.val]⟩ (helperPt y.me) := by
    have := List.Forall₂.get hg.toPoints me (by simpa using lp ▸ me)
    simpa [IsView, hk.me] using this
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (hP W P p hp P.k _ _ k1 k2 hv)
  obtain ⟨parts, -, hparts⟩ := spec_imp_exists (Attempt.asVec_spec (List.replicate B.val a) (by simpa using hB))
  obtain ⟨m, em, hm⟩ := spec_imp_exists (ha.2 B.val parts hB hparts)
  obtain ⟨R, h0, hR⟩ := hF W X O hX geo _ hg groupsOf _ w m hm k.me k.peers p.kid task seed hk.me hk.peer hp.kid rfl rfl
  refine ⟨fun x z => (x.geo = geo ∧ x.key = k) ∧ R x.engine z, ?_, ?_⟩
  · obtain ⟨row, er, hr⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec geo.to_points k.me me)
    rw [for_key_eq, if_pos ⟨serves, few⟩, eg, bind_tc_ok]
    dsimp only
    rw [parts_eq B er (hr ▸ ea) hparts, bind_tc_ok, show shows.Many.of attempts parts = _ from em, bind_tc_ok, serves.1.1]
    exact spec_bind h0 fun x h => (spec_ok _).2 ⟨few, hg, ⟨rfl, rfl⟩, h⟩
  rintro ⟨geo', x, k'⟩ z ⟨⟨e', e⟩, h⟩
  obtain rfl : k = k' := e.symm
  obtain rfl : geo = geo' := e'.symm
  dsimp only at h
  refine ⟨fun b hb => ?_, ?_⟩
  · unfold Preparer.round
    exact spec_bind ((hR x z h).2 b hb) fun ⟨r, x'⟩ c => (spec_ok _).2 ⟨c.1, ⟨rfl, rfl⟩, c.2⟩
  have t := (hR x z h).1
  have st := ((spec_ok _).1 t.step).1
  obtain ⟨⟨lent, back⟩, el, hl⟩ := spec_imp_exists (hG W groupsOf x).1
  rw [sender_eq, show (Preparer.mk geo x k).engine.program_mut groupsOf = _ from el, bind_tc_ok]
  by_cases ps : x.step = .Passed
  swap
  · obtain ⟨rfl, -⟩ : lent = none ∧ _ := (if_neg ps).mp hl
    exact (spec_ok _).2 fun c => ps (st.2 c)
  obtain ⟨rfl, -⟩ : lent = some x.program ∧ _ := (if_pos ps).mp hl
  obtain ⟨r, -, hr⟩ := spec_imp_exists t.program
  obtain _ | q := r
  · exact absurd (st.1 ps) hr
  obtain ⟨sz, rfl, o, node, out⟩ := hr
  obtain ⟨l, hl, h1, h2, -⟩ := spec_imp_exists (Attempt.all_ready out)
  refine spec_bind (outputs_spec x.program (gs := l.map (·.1)) (by
    rw [List.forall₂_map_right_iff]; exact (mapM_ok hl).imp fun a b e => ⟨b.2, e⟩)) fun ⟨gs, _⟩ hgs => ?_
  have hgs : gs.val = l.map (·.1) := hgs
  refine spec_bind (public_spec k2 gs.deref (G := (ofFn o).map readyOf) (by rw [deref_val, hgs]; exact h1) (by simpa using hB)) fun v hv => ?_
  have kd : bytes x.kid.val = P.kid := (Attempt.If.of t.kid).out rfl
  refine spec_bind ((sends O P p hX.toPlays hp).1 k y x.kid x.rid x.shape gs hk) fun s hs => (spec_ok _).2 ?_
  obtain _ | s := s
  · refine absurd ⟨⟨⟨kd, (Attempt.If.of t.shape).out rfl⟩, fun g hg => ?_⟩, _, hgs ▸ h1⟩ hs
    exact Aeneas.Std.Array.ext _ _ (bytes_injective ((h2 g (hgs ▸ hg)).trans kd.symm))
  obtain ⟨-, G, hG', -, hs⟩ := hs
  obtain rfl := Attempt.readies_unique (hgs ▸ h1) hG'
  refine ⟨sz, o, node, ?_, by simpa only [List.flatMap_map] using hv⟩
  rw [← show bytes x.rid.val = z.rid from (Attempt.If.of (t.names (.inr sz)).1).out rfl]
  simpa only [List.map_ofFn, Function.comp_def] using hs
omit [Streams] in
theorem sender_returns (guards : Guards) : Wide → ∀ (X : Streams) O, Plays X.toExt O → ∀ (P : Setting) p, IsPublic p P → ∀ k (y : HelperKey P), IsHelperKey k y →
    ∀ (x : engine.Helper Groups) geo s, Small x.program.parts.val → Play.Node.sends ⟨p, k, geo, x, none⟩ = ok s →
    ∃ r, Preparer.sender ⟨geo, x, k⟩ p = ok r := by
  intro W X O hX P p hp k y hk x geo s hB h
  unfold Play.Node.sends at h
  obtain ⟨⟨lent, back⟩, el, h⟩ := bind_ok h
  obtain _ | m := lent
  · rw [sender_eq, show (Preparer.mk geo x k).engine.program_mut groupsOf = _ from el, bind_tc_ok]
    exact ⟨_, rfl⟩
  have hm : m = x.program := by
    have g := (guards W groupsOf x).1
    rw [show x.program_mut groupsOf = _ from el, spec_ok] at g
    by_cases ps : x.step = .Passed
    · obtain ⟨e, -⟩ : some m = some x.program ∧ _ := (if_pos ps).mp g
      exact Option.some.inj e
    · obtain ⟨e, -⟩ : some m = none ∧ _ := (if_neg ps).mp g
      cases e
  obtain ⟨gs, eg, h⟩ := bind_ok h
  obtain ⟨l, hl, eg⟩ := bind_ok eg
  simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok] at h
  obtain ⟨s', es, h⟩ := bind_ok h
  obtain ⟨o, eo, es⟩ := bind_ok es
  obtain _ | z := o
  · simp [Play.need] at es
  have hf : List.Forall₂ (fun a g => ∃ a', a.ready = ok (g, a')) m.parts.val gs.val := by
    rw [asVec_val (show asVec _ = _ from eg)]
    exact (mapM_ok hl).imp fun a b e => by
      obtain ⟨⟨g, a'⟩, c, e⟩ := bind_ok (show a.ready >>= (fun r => ok r.1) = ok b from e)
      cases ok_inj e; exact ⟨_, c⟩
  obtain ⟨⟨g, m'⟩, eg', hg⟩ := spec_imp_exists (outputs_spec m hf)
  obtain rfl : g = gs := vec_eq hg
  have c := (sends O P p hX hp).1 k y x.kid x.rid x.shape g hk
  rw [eo, spec_ok] at c
  obtain ⟨-, G, hG, -, -⟩ := c
  have kk : P.k ≤ 128 := by have := P.helpers; omega
  have lG : G.length < 2 ^ 32 := by
    rw [← hG.length_eq, ← hf.length_eq, hm]; exact hB
  obtain ⟨v, ev, -⟩ := spec_imp_exists (public_spec kk g.deref (G := G) (by rw [deref_val]; exact hG) lG)
  rw [sender_eq, show (Preparer.mk geo x k).engine.program_mut groupsOf = _ from el, bind_tc_ok]
  dsimp only
  rw [eg', bind_tc_ok, ev, bind_tc_ok, eo, bind_tc_ok]
  exact ⟨_, rfl⟩
omit [Streams] in
theorem inGames_of (hG : Guards) : InGames := fun W X P p hp k y hk =>
  ⟨suits hp hk, fun O hX => sender_returns hG W X O hX P p hp k y hk⟩
end Refine.GyreHelpedBatch.Preparing
