import Refine.GyreHelpedBatch.Proof.KeygenMiddle
/-! # Batch 2, the keys and the last delivery -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {y : Party w.c}
  {x : keygen.Party}
theorem first_part {o : Key.Out1 Fq} (v : alloc.vec.Vec U32) (hs : Holds v.val (ofFn o.s1 ++ ofFn o.s2)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) v ⟨key.N1⟩ ⦃ s => Holds s.val (ofFn o.s1) ∧ s.val = v.val.take 1280 ⦄ := by
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have sl : v.val.length = 2816 := by rw [hs.length, List.length_append, List.length_ofFn, List.length_ofFn]
  step as ⟨s, u1, u2⟩
  have := hs.slice 0 1280
  rw [List.drop_zero, List.drop_zero, List.take_left' List.length_ofFn] at this
  rw [u1, List.slice, List.drop_zero, Nat.sub_zero, n1]
  exact ⟨this, rfl⟩
theorem base_eq (A : Mat) (s : Vec 5 Fq) (p : Fin 256) : elem (slots.baseAt A s p) = pack (0, 8 • s, 16 • A.app s) ⟨28 + p, by omega⟩ := by
  have e (c : Fin 11) : slots.baseAt A s p c = slots.coords (slots.base A s p) c := by
    have := congrFun (Key.baseAt_lane slots A s p c) 0
    rw [Key.Slots.baseAt, Finset.sum_apply] at this
    exact this
  rw [funext e, slots_coords, elem_coords]
  rfl
variable (hX : Draws X O) {j : Fin w.c.M} {o : Key.Out1 Fq} (h : Helping O w y x j)
  (dr : y.drawn O w j = some o) (hs : Holds x.s.val (ofFn o.s1 ++ ofFn o.s2)) (b : Slice U8) (hb : Small b.val)
include hX h dr hs hb
theorem vector_step (ha : Awaits O w x) (m : Between O w y x j o .Vector) :
    x.vector b ⦃ r x' => Steps O w (mid O w y j (bytes b.val)) r x' ⦄ := by
  obtain ⟨s1, sa, se, hr, ne⟩ := m
  obtain ⟨l, el, hl⟩ := h.linked
  have bd := w.bounds
  have n2 : key.N2.val = 6 * 256 := by simp [key.N2]
  unfold keygen.Party.vector mid Party.hear
  rw [show y.node O w j = _ from sa 0]
  simp only [tailT, List.length_map, List.length_ofFn, firsts (β := Unit), fit_iff, s1, one_ne_zero, if_false]
  refine WP.spec_bind (unseal_spec hX j b _ _ h.steady h.me h.linked.lasts h.dg se (by rw [List.length_ofFn, n2]) (by omega) hb) ?_
  rintro ⟨r, x1⟩ g
  rw [show keygen.T_STAGE.val = 1 by simp [keygen.T_STAGE]] at g
  generalize ofFn _ = own at g ⊢
  cases r <;> cases e : y.unsealed O w j 1 own (bytes b.val) <;> rw [e] at g <;> try exact g.elim
  swap
  · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i a z
  obtain ⟨g1, g2, d, rfl, hd⟩ := g
  obtain ⟨d', ed⟩ := unsealed_ok e
  rw [ed] at hd
  simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok, Except.bind, ed]
  refine WP.spec_bind (interpolate_spec (x := { x with dg := d }) _ _ ⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩
    (by rwa [deref_val]) g2 (by omega)) fun r g => ?_
  rw [n2] at g
  split_ifs at g ⊢ <;> cases r <;> try exact g.elim
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 g
  rename_i t
  rw [zero_holds] at g
  generalize hps : polysOf w.c.M (6 * 256) z.1 = ps at *
  replace g : Holds t.val (ofFn (Key.atZero (6 * 256) ps)) := g
  generalize hy : ({ Party.after w { y with dg := d' } [.sealed ps] with t := Key.atZero (6 * 256) ps } : Party w.c) = y'
  have st : StandsAt O w j y' fun τ => tailB w j o (y.forms O w j) τ y.rho (Key.atZero (6 * 256) ps) :=
    hy ▸ sa.next (fun _ => rfl) rfl fun τ => by
      rw [tailT, Plan.after_sealed_sealed, if_pos (by rw [← hps, polys_length, List.length_map, List.length_ofFn])]
  have nd : ∃ r c k, y'.node O w j = .deal r c k := by
    rw [show y'.node O w j = _ from st 0]
    unfold tailB batch
    beta_reduce
    rw [if_neg (by omega)]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨r, c, k, nd⟩ := nd
  have mv : ∀ {s p q u}, Helping O w y' { x with dg := d, t := t, step := s, products := p, products_nonce := q, «public» := u } j :=
    hy ▸ h.moved rfl rfl rfl rfl rfl rfl hd rfl rfl rfl rfl rfl rfl rfl
  have yr : y'.rho = y.rho := hy ▸ rfl
  have yt : y'.t = Key.atZero (6 * 256) ps := hy ▸ rfl
  have dr' : y'.drawn O w j = some o := hy ▸ dr
  rw [← yr] at hr ne
  rw [← yt] at g
  simp only [branch_Ok, bind_tc_ok]
  rw [toss_same (fun t k e => by cases nd.symm.trans e), Party.speak, nd]
  refine WP.spec_bind (public_of_spec (κ := fun _ => 0) h.steady.shape _ _ _ hr (by rwa [deref_val])
    (by simp [Std.Array.repeat, bytes]; rfl)) fun r g' => ?_
  cases r with
  | Err e => exact absurd g'.2 ne
  | Ok p =>
  simp only [branch_Ok, bind_tc_ok, links_eq (x := { x with dg := d, t := t }) el, Std.lift]
  refine two_steps (helper_keys (y := y') _ h.steady.sizes.2.2.1 (hy ▸ hl)) fun keys hk => ?_
  refine WP.spec_bind (first_part x.s hs) fun s ⟨u1, _⟩ => ?_
  refine WP.spec_bind (sigma_spec s g'.2 u1) fun sigma hσ => ?_
  refine WP.spec_bind (slots_spec (x := { x with dg := d, t := t }) j mv.steady mv.dealt) fun ks hks => ?_
  have base : HoldsF sigma.val (ofFn fun p => elem (slots.baseAt ((expand y'.rho).getD 0) (((y'.drawn O w j).map (·.s1)).getD 0) p)) := by
    rw [dr']
    simp only [Option.map_some, Option.getD_some, base_eq]
    exact hσ
  refine WP.spec_bind ((keyPrograms' (helperPt j)).2 _ _ _ ks sigma (by omega) (by omega) hks base) fun prog hprog => ?_
  obtain ⟨R, r1, r2⟩ := follows ‹_› X O hX x.geo _ h.steady.geo _ _ (y'.second O w j) prog hprog x.me keys x.run x.products_task
    x.products_nonce (h.steady.me.trans h.me.symm) hk h.steady.run ha.1 ha.2
  refine WP.spec_bind r1 fun hp hR => ?_
  simp only [wipe_bytes, bind_tc_ok]
  refine WP.spec_bind (Sim.round (p := y'.second O w j) ⟨R, hR, r2⟩ x.products_task.to_slice (by simp [GyreHelped.Small])) ?_
  rintro ⟨out, hp'⟩ ⟨u1, u2, -⟩
  rw [to_slice_val, ha.1] at u1 u2
  unfold Party.relay
  rw [show (y'.second O w j).task = batchTask O w "products" from rfl]
  generalize Helper.round O _ _ _ = z at u1 u2 ⊢
  obtain ⟨z1, z⟩ := z
  cases out <;> cases z1 <;> try exact u1.elim
  · simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨u1, rfl, j, o, p, hp', mv.moved rfl rfl rfl rfl rfl rfl mv.dg rfl rfl rfl rfl rfl rfl rfl, dr', hs, hr, g, ne, rfl,
      g'.2.pk, rfl, u2⟩
  · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 u1
theorem products_step (hp : y.phase = .products) (st : x.step = .Products) {p g} (hr : bytes x.rho.val = ofFn y.rho) (ht : Holds x.t.val (ofFn y.t))
    (ne : expand y.rho ≠ none) (ep : x.public = some p) (pk : bytes p.pk.val = (PK.of (y.rho, (expand y.rho).getD 0) y.t).encode)
    (e : x.products = some g)
    (s : Sim O keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram (fun p x => p.sigmas ⦃ s => BySlot s.val x ⦄) x.geo (y.second O w j) g y.two) :
    keygen.Party.impl.products x b ⦃ r x' => Steps O w (y.helps O w j (bytes b.val)) r x' ⦄ := by
  have := Wide.max
  have bd := w.bounds
  have sz := h.steady.sizes
  have hm : w.me < w.c.M := h.me ▸ j.2
  unfold keygen.Party.impl.products Party.helps Party.relay
  rw [hp]
  simp only [e, core.option.Option.take, ok_or_some, branch_Ok, bind_tc_ok, Std.uncurry_apply_pair]
  refine WP.spec_bind (s.round b hb) ?_
  rintro ⟨out, g'⟩ ⟨u1, u2, u3⟩
  generalize Helper.round O _ _ _ = z at u1 u2 u3 ⊢
  obtain ⟨z1, z⟩ := z
  cases out <;> cases z1 <;> try exact u1.elim
  swap
  · simp only [Std.uncurry_apply_pair, branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 u1
  simp only [Std.uncurry_apply_pair, branch_Ok, bind_tc_ok, Except.bind]
  refine WP.spec_bind u3.step fun t ⟨t1, _⟩ => ?_
  simp only [step_open, bind_tc_ok, decide_eq_true_eq]
  split
  · rw [if_neg fun c => ‹t ≠ _› (t1.2 c)]
    exact (spec_ok _).2 ⟨u1, st, j, o, p, g', h.moved rfl rfl rfl rfl rfl rfl h.dg rfl rfl rfl rfl rfl rfl rfl, dr, hs, hr, ht, ne, ep, pk, rfl, u2⟩
  have ps : z.stage = .passed := t1.1 (not_not.1 ‹_›)
  rw [if_pos ps]
  refine WP.spec_bind (u3.names (.inr ps)).2 fun dg hdg => ?_
  refine WP.spec_bind u3.program fun q hq => ?_
  cases q with
  | none => exact absurd ps hq
  | some q =>
  obtain ⟨-, -, a, ea, ha⟩ := hq
  simp only [ok_or_some, branch_Ok, bind_tc_ok]
  refine WP.spec_bind ha fun sg hsg => ?_
  have sl := hsg.get.1
  rw [if_neg (by simp; scalar_tac)]
  have l0 (v : alloc.vec.Vec _) (hv : v.val = []) : keygen.Party.impl.products_loop ⟨0#usize, sg.len⟩ sg v ⦃ r => r.val = sg.val ⦄ := by
    unfold keygen.Party.impl.products_loop
    refine spec_mono (push_loop _ (fun i e => e = sg.val[i]!) _ v hv ?_ ?_) fun r h => List.ext_getElem (by simpa using h.1) fun (i : ℕ) h1 h2 => ?_
    · intro i it it' z hi e hz
      have hi : i.val < sg.val.length := by simpa using hi
      simp only [keygen.Party.impl.products_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get sg i hi as ⟨u, hu⟩
      rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
      step as ⟨z', hz'⟩
      exact ⟨u, z', hu, hz', rfl⟩
    · intro it it' z e
      simp [keygen.Party.impl.products_loop.body, e]
    · have := h.2 i (by simpa using h2)
      rwa [getElem!_pos r.val i h1, getElem!_pos sg.val i h2] at this
  refine WP.spec_bind (l0 _ (with_capacity_val _)) fun kept hkept => ?_
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (party_absorb (y := { y with phase := .products, two := z }) hX _ dg.to_slice (by simp [GyreHelped.Small])
    (by exact h.dg)) fun x1 ⟨d, e1, e2⟩ => ?_
  subst e1
  rw [to_slice_val, hdg] at e2
  simp only [ep, core.option.Option.as_ref, ok_or_some, branch_Ok, bind_tc_ok, vec_clone]
  refine WP.spec_bind (committee_bytes h.steady.shape) fun cb hcb => ?_
  have cl : cb.val.length = 25 := by rw [← bytes_length, hcb]; simp [Committee.bytes]
  have pl : p.pk.val.length = 1952 := by rw [← bytes_length, pk]; exact (decode_of _ _).1
  refine WP.spec_bind (hX.digest _ _ ⟨(named "kid" rfl (by simp)).1, by simp [GyreHelped.Small, Array.make, cl, pl]⟩) fun kid hkid => ?_
  rw [(named "kid" rfl (by simp)).2] at hkid
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, hcb, pk, e2, h.steady.run] at hkid
  have kp := finish_kept (y := { y with phase := .products, two := z }) (j := j) (x := a) ea
  rw [show Party.drawn O w { y with phase := .products, two := z } j = some o from dr, Option.map_some, Option.getD_some] at kp
  generalize hy : Party.finish O w { y with phase := .products, two := z } j = fin at kp ⊢
  obtain ⟨msg, y'⟩ := fin
  dsimp only at kp
  obtain ⟨em, ph, ek, er, et, el, eu, eg, ed⟩ : msg = y'.last O w ∧ y'.phase = .final ∧ bytes kid.val = ofFn y'.kid ∧ y'.rho = y.rho ∧ y'.t = y.t ∧
      y'.lasting = y.lasting ∧ y'.runKey = y.runKey ∧ y'.got = y.got ∧ bytes d.val = y'.dg := by
    cases hy
    exact ⟨rfl, rfl, hkid, rfl, rfl, rfl, rfl, rfl, e2⟩
  rw [← er] at hr ne
  rw [← et] at ht
  have lk : Linked w y' x := by unfold Linked; rw [el, eu]; exact h.linked
  have dl : Dealt O w y' x j := by unfold Dealt takenOf Party.stream; rw [eu, eg]; exact h.dealt
  have k1 : (fun v : Fin (5 * 256) => y'.kept v) = o.s1 := funext fun v => by rw [kp]; exact dif_pos v.2
  have k2 : BySlot kept.val fun (a : Fin w.c.N) p c => y'.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val) := by
    rw [hkept]
    convert hsg using 4 with i p c
    rw [kp]
    dsimp only
    rw [dif_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, flat_at]
  have sl' : x.s.val.length = 2816 := by rw [hs.length, List.length_append, List.length_ofFn, List.length_ofFn]
  have k0 : Holds (x.s.val.take 1280) (ofFn fun v : Fin (5 * 256) => y'.kept v) := by
    have := hs.slice 0 1280
    rwa [List.drop_zero, List.drop_zero, List.take_left' List.length_ofFn, ← k1] at this
  refine WP.spec_bind (public_of_spec h.steady.shape _ _ _ hr (by rwa [deref_val]) ek) fun r g => ?_
  cases r with
  | Err e => exact absurd g.2 ne
  | Ok p' =>
  have sd : ∀ {a b c d e f g}, Unmoved O w { x with products := a, sigma := b, dg := c, kid := d, helper_key := e, holder_key := f, «public» := g } :=
    ⟨h.steady.1, h.steady.2, h.steady.3, h.steady.4, h.steady.5⟩
  simp only [branch_Ok, bind_tc_ok]
  refine WP.spec_bind (make_helper_key_spec (y := y') j p' sd h.me lk.lasts dl g.2) ?_
  rintro _ ⟨hk, rfl, hhk⟩
  simp only [branch_Ok, bind_tc_ok]
  have last (f : Option key.HolderKey) (hf : Out (w.c.IsHolder w.me) (fun k => ∃ i : Fin w.c.N, w.c.holder i = w.me ∧ IsHolderKey k (y'.holderKey O w i)) f)
      (x0 : keygen.Party) (e0 : x0 = { x with products := none, sigma := kept, dg := d, kid := kid, helper_key := some hk, holder_key := f, «public» := some p' }) :
      x0.last_message ⦃ r => ∃ m, r = .Ok m ∧ x0.forget_run ⦃ x2 => Steps O w (.ok (msg, y')) (.Ok m) { x2 with step := .Final } ⦄ ⦄ := by
    subst e0
    refine spec_mono (last_message_spec (y := y') hX levels sd hm lk hr ht ek ed (by dsimp only; omega) k0 k2 rfl g.2) ?_
    rintro _ ⟨m, rfl, hm'⟩
    refine ⟨m, rfl, spec_mono (party_forget_spec _) fun x2 ⟨f1, f2, f3, f4, f5, _, f7, f8, f9, f10, f11⟩ => ⟨em ▸ hm', ?_⟩⟩
    dsimp only at f1 f2 f3 f4 f5 f7 f8 f9 f10 f11
    unfold Rel
    rw [ph]
    refine ⟨rfl, ⟨f1 ▸ h.steady.1, f2 ▸ h.steady.2, f3 ▸ h.steady.3, f4 ▸ h.steady.4, f5 ▸ h.steady.5⟩, ?_⟩
    rw [if_pos hm]
    obtain ⟨l, l1, l2⟩ := lk.lasts
    rw [l1] at f11
    obtain ⟨l', l3, l4⟩ := Option.map_eq_some_iff.1 f11
    exact ⟨⟨l', l3, l4 ▸ l2⟩, f7 ▸ ek, f8 ▸ ⟨trivial, g.2⟩, f9 ▸ hf, f10 ▸ ⟨hm, j, h.me, hhk⟩⟩
  split
  · refine WP.spec_bind (first_part x.s hs) fun s ⟨u1, _⟩ => ?_
    refine WP.spec_bind (to_vec32 s) fun s1 u2 => ?_
    rw [clone_vec _ (fun v => clone_vec _ (fun _ => rfl) v), bind_tc_ok]
    have hh : w.c.IsHolder w.me := .inl (sz.2.2.2.2.2.2 ▸ ‹_›)
    refine WP.spec_bind (make_holder_key_spec (y := y') p' s1 kept sd hh lk.lasts h.drawn g.2 (by rw [u2, k1]; exact u1) k2) ?_
    rintro _ ⟨ho, rfl, hho⟩
    simp only [branch_Ok, bind_tc_ok]
    refine WP.spec_bind (last (some ho) ⟨hh, hho⟩ _ rfl) ?_
    rintro _ ⟨m, rfl, fm⟩
    simp only [branch_Ok, bind_tc_ok, core.mem.drop]
    exact WP.spec_bind fm fun x2 h2 => (spec_ok _).2 h2
  · refine WP.spec_bind (last x.holder_key (by rw [h.holder]; exact fun c => c.elim (fun c => ‹¬ _› (sz.2.2.2.2.2.2 ▸ c)) (by omega)) _ rfl) ?_
    rintro _ ⟨m, rfl, fm⟩
    simp only [branch_Ok, bind_tc_ok, core.mem.drop]
    exact WP.spec_bind fm fun x2 h2 => (spec_ok _).2 h2
end Refine.GyreHelpedBatch
