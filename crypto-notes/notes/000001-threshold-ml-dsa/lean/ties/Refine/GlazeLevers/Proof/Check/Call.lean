import Refine.GlazeLevers.Proof.Check.Small
/-! # The weights of a call -/
noncomputable section
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open glaze_lasting (zq.Zq error.Abort)
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)
open GlazeSamples (Loaded IsLoaded IsWrite IsToward IsOn Load.Laws Packed.Laws Tags.Joins hashed dot)
open GlazeSamples.Check (Call Read Tested lane_step lane_end powers_of toward_spec hashed_length)
open GlazeLasting (ZQ IsZ AreZ Alike PairsIs outcome need due packZ isZ_zero check_eq need_then need_ok need_pos need_neg branch_ok branch_err residual_err others_mem others_length)
open GlazeLasting.Check (Claim ClaimsAre Few PowersAre timesX joined inner lanes weights target context held_iff held_length held_get held_set rel_get rel_push
  range_map_succ vec_at vec_mut vec_at' vec_mut' slice_at range_set range_at set_z zclone to_vec_of take_succ! nats_at deref_z or_zero gate alike_of check_alike go_opt)

variable [Ext] [GlazeLasting.Arith.Laws] [Class.Laws] [B : Session.Base]
theorem keys_loop {s σ} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (g : Usize) (hg : g.val < σ.plan.groups) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    check.Session.call_loop0 ⟨0#usize, alloc.vec.Vec.len s.keys⟩ s.pairs.set s.pairs.place s.pairs.keys s.plan s.load s.sid s.weighed s.stage s.draws s.vectors
      s.weights s.keyed s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix s.early s.pads s.held s.tags s.keys s.verdict s.spent g v ⦃ r =>
      AreZ r.val (σ.keys.flatMap (ofGroup σ g.val ·.joined)) ∧ r.val.length = 10 * (σ.size - 1) ⦄ := by
  have keys := h.fine.keys
  rw [if_neg (by omega)] at keys
  have lk := h.macs.2.length_eq
  have := h.fine.size; have := usize_big
  unfold check.Session.call_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((σ.keys.take i).flatMap (ofGroup σ g.val ·.joined)) ∧ r.val.length = 10 * i) _ _ _ _ (by simp)
    (by simp [hv, AreZ.empty]) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi' : i.val < s.keys.val.length := by simpa using hi
    have q := rel_get h.macs.2 hi'
    have lq := (keys.2.1 σ.keys[i.val]! (by rw [getElem!_pos σ.keys _ (by omega)]; exact List.getElem_mem _)).1
    simp only [check.Session.call_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at s.keys i hi', secret_deref]
    refine spec_bind (of_group_spec _ _ h.plan (deref_z q.2) lq g hg h.fine.plan.2.2.2.1) fun x hx => ?_
    have lx : x.val.length = 10 := hx.length.trans (group_length lq hg)
    refine spec_bind (MoulinUnaided.secret_extend _ (fun _ => rfl) y x (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr, List.length_append]; omega⟩
    rw [hr, take_succ! (by omega), List.flatMap_append, List.flatMap_singleton]; exact h1.append hx
  · rintro it it' y e ⟨h1, h2⟩
    simp only [check.Session.call_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val] at h1 h2
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h1, by omega⟩

variable [Ring.Laws]
omit [Class.Laws] B in
theorem call_loop {s σ} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (n : Usize) (hn : n.val = σ.plan.n) {w : ℕ → List F} (W : alloc.vec.Vec (alloc.vec.Vec U64))
    (hW : List.Forall₂ (fun v w => Holding v.val w) W.val ((List.range 5).map w)) (lw : ∀ l, (w l).length = σ.plan.n)
    (p : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta) (lb : beta.length = 5)
    (pads : Slice zq.Zq) {both} (hb : AreZ pads.val both) (l2 : both.length = 10) (own keyed : alloc.vec.Vec zq.Zq) (e1 : own.val = [])
    (e2 : keyed.val = []) (cl : alloc.vec.Vec U64) {t : ℕ → F} (ht : Holding cl.val ((List.range 5).map t)) :
    check.Session.call_loop1 ⟨0#usize, session.LANES⟩ s.vectors s.keyed s.rest s.slots n pads W p (alloc.vec.Vec.new _) own cl keyed ⦃ r =>
      let lane := List.range 5; let phi l : List ZQ := (GlazeLasting.Ring.functional (w l)).map Int.cast
      List.Forall₂ (AreZ ·.val ·) r.1.val (lane.map fun l => (GlazeLasting.Ring.text.adjoint 32 σ.a (phi l)).map (-·)) ∧ (∀ l < 5, (GlazeLasting.Ring.text.adjoint 32 σ.a (phi l)).length = 8192) ∧
      AreZ r.2.1.val (lane.map fun l => joined beta both l + inner (phi l) σ.rest) ∧
      Holding r.2.2.1.val (lane.map fun l => t l - inner (w l) σ.slots) ∧ AreZ r.2.2.2.val (lane.map fun l => inner (phi l) σ.keyed) ⦄ := by
  have el := lanes_val
  have fit := whole h.fine
  have lr : σ.rest.length = σ.plan.n := by have := h.fine.keys; rw [if_neg (by omega)] at this; exact this.2.2
  have lW : W.val.length = 5 := by simpa using hW.length_eq
  unfold check.Session.call_loop1
  refine index_loop _ (fun k r => let lane := List.range k; let phi l : List ZQ := (GlazeLasting.Ring.functional (w l)).map Int.cast
      List.Forall₂ (AreZ ·.val ·) r.1.val (lane.map fun l => (GlazeLasting.Ring.text.adjoint 32 σ.a (phi l)).map (-·)) ∧ (∀ l < k, (GlazeLasting.Ring.text.adjoint 32 σ.a (phi l)).length = 8192) ∧
      AreZ r.2.1.val (lane.map fun l => joined beta both l + inner (phi l) σ.rest) ∧
      Holding r.2.2.1.val ((List.range 5).map fun l => if l < k then t l - inner (w l) σ.slots else t l) ∧
      AreZ r.2.2.2.val (lane.map fun l => inner (phi l) σ.keyed)) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simpa [e1] using AreZ.empty, by simpa using ht, by simpa [e2] using AreZ.empty⟩ ?_ ?_
  · rintro i it it' ⟨v1, o, c, k⟩ hi e ⟨h1, h0, h3, h4, h5⟩
    dsimp only at h1 h0 h3 h4 h5
    have hi' : i.val < W.val.length := by omega
    have hw := rel_get hW hi'
    rw [range_at _ (by omega)] at hw
    have lc : i.val < c.val.length := by rw [held_length h4]; simp; omega
    have hc := held_get h4 lc
    rw [range_at _ (by omega), if_neg (by omega)] at hc
    have n1 : v1.val.length = i.val := by simpa using h1.length_eq
    have n3 : o.val.length = i.val := by simpa using h3.length
    have n5 : k.val.length = i.val := by simpa using h5.length
    simp only [check.Session.call_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vec_at W i hi', secret_deref, secret_deref_mut, vec_at c i lc, vec_mut c i lc,
      joined_eq, lifted_eq, negated_eq]
    refine spec_bind (Ring.Laws.functional _ (w i.val) (by simpa using hw) (by rw [lw]; exact fit.1) (by rw [lw]; have := fit.2; omega)) fun phi hphi => ?_
    have lphi : phi.val.length = n.val := by simpa [GlazeLasting.Ring.functional_length, lw, hn] using congrArg List.length hphi
    refine spec_bind (GlazeLasting.Check.lifted_loop phi n lphi _ rfl) fun g hg => ?_
    rw [hphi] at hg
    have lg : g.val.length = σ.plan.n := by simpa [GlazeLasting.Ring.functional_length, lw] using hg.length
    have dot {x : alloc.vec.Vec zq.Zq} {u} (hx : AreZ x.val u) (lx : u.length = σ.plan.n) :
        glaze_lasting.zq.dot g.deref x.deref ⦃ r => IsZ r (inner ((GlazeLasting.Ring.functional (w i.val)).map Int.cast) u) ⦄ := by
      have := hx.length
      refine spec_mono (GlazeLasting.Arith.Laws.dot g.deref x.deref (by simpa using hg) (by simpa using hx) (by simp; omega) (by have := fit.2; simp; omega)) fun r hr => ?_
      simpa [GlazeLasting.Check.inner, lg, GlazeLasting.Ring.functional_length, lw] using hr
    refine spec_bind (dot h.residues.2.1 h.fine.lasting.2.1) fun z hz => ?_
    refine spec_bind (MoulinUnaided.secret_push _ _ _ (by scalar_tac)) fun k1 hk1 => ?_
    refine spec_bind (GlazeLasting.Check.joined_spec _ (by simpa using hp) pads hb (by omega) i (by omega)) fun z1 hz1 => ?_
    refine spec_bind (dot h.residues.2.2.1 lr) fun z2 hz2 => spec_bind (GlazeLasting.Arith.Laws.add hz1 hz2) fun z3 hz3 => ?_
    refine spec_bind (MoulinUnaided.secret_push _ _ _ (by scalar_tac)) fun o1 ho1 => ?_
    refine spec_bind (GlazeLasting.Check.fp_dot _ _ (by simpa using hw) (by simpa using h.slots.1) (by rw [lw, h.fine.lasting.2.2.1])
      (by rw [lw]; have := fit.2; omega)) fun f1 hf1 => ?_
    refine spec_bind (MoulinUnaided.fp_sub hc hf1) fun f2 hf2 => ?_
    refine spec_bind (Ring.Laws.adjoint _ 32 σ.a g.deref _ h.vectors (by simpa using hg)
      (by simp [GlazeLasting.Ring.functional_length, lw, h.fine.vectors, Plan.n])) fun b hb => ?_
    have lb' : (GlazeLasting.Ring.text.adjoint 32 σ.a ((GlazeLasting.Ring.functional (w i.val)).map Int.cast)).length = 8192 := adjoint_length ..
    refine spec_bind (GlazeLasting.Check.negated_loop b hb) fun b1 hb1 => ?_
    step as ⟨v11, e11⟩
    refine ⟨_, rfl, ?_⟩
    simp only [range_map_succ (n := i.val), e11, ho1, hk1, alloc.vec.Vec.set_val_eq]
    refine ⟨rel_push h1 hb1, fun l hl => ?_, h3.push hz3, lane_step (fun l => t l - inner (w l) σ.slots) t 5 i.val ▸ held_set h4 i.val hf2, h5.push hz⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
    exacts [h0 l c, lb']
  · rintro it it' ⟨v1, o, c, k⟩ e ⟨h1, h0, h3, h4, h5⟩
    simp only [check.Session.call_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [el] at h1 h0 h3 h4 h5
    exact ⟨_, rfl, h1, h0, h3, lane_end (fun l => t l - inner (w l) σ.slots) t 5 ▸ h4, h5⟩

variable [GlazeLasting.Streams.Laws]
theorem call_spec {s σ} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (g : Usize) (hg : g.val < σ.plan.groups) (cx) (c : Slice glaze_lasting.check.Claim) {x}
    (hc : ClaimsAre c.val x) (fit : ∀ a ∈ x, ∀ t ∈ a.terms, t.1 < σ.plan.n) :
    Runs (check.Session.call s g cx c) (call σ g.val (bytes cx.val) x) fun r y => CallIs σ.size r.1 y.1 ∧ r.1.context = cx ∧ AreZ r.2.val y.2 ∧ y.2.length = 5 := by
  have el := lanes_val
  have en : (alloc.vec.Vec.len s.slots).val = σ.plan.n := by rw [vec_len_val, held_length h.slots.1, h.fine.lasting.2.2.1]
  have ep : s.pairs.place.val = σ.pairs.place := by rw [h.pairs.1]
  have lk : s.keys.val.length ≤ 32 := by
    have := h.fine.keys; rw [if_neg (by omega)] at this; have := h.macs.2.length_eq; have := h.fine.size; omega
  have := usize_big
  unfold check.Session.call call
  simp only [secret_deref, secret_new, bind_tc_ok, lanes_eq, powers_eq]
  refine .step (spec_mono (B.toward _ g h (ep ▸ h.pairs.2.2.2.2.1) hg) fun pads hpads => ?_)
  rw [ep] at hpads
  have L := GlazeLasting.Check.lanes_spec GlazeLasting.Streams.Laws.draw_p cx c hc session.LANES _ (en ▸ fit)
  rw [el, en] at L
  refine .bind L ?_
  rintro ⟨W, V, b⟩ ⟨psi, beta⟩ - ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [uncurry_apply_pair, pure]
  refine .some ?_
  step as ⟨i, hi⟩
  have : i.val * s.keys.val.length ≤ 10 * 32 := Nat.mul_le_mul (by omega) lk
  step as ⟨i2, _⟩
  refine spec_bind (keys_loop h ready g hg _ rfl) fun keys ⟨k1, k2⟩ => ?_
  refine spec_bind (GlazeLasting.Check.powers_spec _ (by simpa using h3) (by omega)) fun p hp => ?_
  refine spec_bind (call_loop h ready _ en W h1 (fun l => by simp [weights]) p hp h4 pads hpads (toward_length h.fine h.pairs.2.2.2.2.1 hg) _ _ rfl rfl V h2) ?_
  rintro ⟨v3, s1, s2, k⟩ ⟨r1, r0, r3, r4, r5⟩
  refine (spec_ok _).2 ⟨⟨rfl, ⟨(powers_of h4).2 hp, h4⟩, ⟨r1, ?_⟩, ⟨r3, by simp⟩, ⟨r4, by simp⟩, k1, k1.length ▸ k2⟩, rfl, r5, by simp⟩
  rw [List.map_map, List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  simp only [List.forall_mem_map, List.mem_range, Function.comp, List.length_map]
  exact r0

end Refine.GlazeLevers.Check
