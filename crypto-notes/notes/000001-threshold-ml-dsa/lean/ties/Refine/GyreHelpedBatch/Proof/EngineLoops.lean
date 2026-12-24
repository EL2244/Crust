import Refine.GyreHelpedBatch.Proof.EngineLoopsB
/-! # The loops of a helper's steps -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- After `k` coordinates of a fold's inner products: the places used, the masks kept and the values to send. -/
def Done (τ cv : ℕ → Fq) (H : List (Ext Fq)) (i j k : ℕ) (a b : Usize) (hm vals : alloc.vec.Vec U32) : Prop :=
  a.val = i + k ∧ b.val = j + k ∧ Holds hm.val ((List.range k).map fun t => τ (i + t)) ∧
    Holds vals.val ((List.range k).map fun t => H.getD (t / 16) 0 (.ofNat 16 t) - τ (i + t) - cv (j + t))

variable [Wide] {P : Type} (I : shows.Program P)
theorem fold_inner0 {τ cv : ℕ → Fq} {nr nc : ℕ} {H : List (Ext Fq)} (x : engine.Helper P) (ch) (a b : Usize) (hm h vals) (p : Usize)
    (hr : Holds x.randoms.val ((List.range nr).map τ)) (hc : Holds x.covers.val ((List.range nc).map cv)) (hH : Coins h.val H)
    (hp : p.val < H.length) (h1 : x.at_random.val + 16 * H.length ≤ nr) (h2 : x.at_cover.val + 16 * H.length ≤ nc)
    (h3 : nr < 2 ^ 32) (h0 : Done τ cv H x.at_random.val x.at_cover.val (16 * p.val) a b hm vals) :
    engine.Helper.fold_shows_loop0_loop0 I ⟨0#usize, 16#usize⟩ x.id x.m x.shape x.keys x.kid x.task x.nonce x.step x.program x.view x.rid x.dg x.own x.fresh x.randoms x.covers a b x.pending x.pending_masks x.log x.plan x.u x.v x.z ch x.gamma x.last_coin hm x.tested x.sent h vals p ⦃ r => ∃ a b hm' vals',
      r = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * (p.val + 1)) a b hm' vals' ⦄ := by
  have := Wide.max
  have hl := hH.length
  unfold engine.Helper.fold_shows_loop0_loop0
  refine index_loop _ (fun c s => ∃ a b hm' vals', s = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * p.val + c) a b hm' vals') _ _ _ _ (by simp)
    ⟨a, b, hm, vals, rfl, h0⟩ ?_ ?_
  · rintro c it it' _ hc' e ⟨a, b, hm, vals, rfl, d1, d2, d3, d4⟩
    have hc' : c.val < 16 := hc'
    have l1 : hm.val.length = 16 * p.val + c.val := by simpa using d3.length
    have l2 : vals.val.length = 16 * p.val + c.val := by simpa using d4.length
    simp only [engine.Helper.fold_shows_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with take_random_spec I { x with at_random := a, at_cover := b, chunk := ch, h_masks := hm } hr (by dsimp only; omega)
      as ⟨m, x1, hm1, a1, hx1, ha1⟩
    subst hx1
    step with take_cover_spec I { x with at_random := a1, at_cover := b, chunk := ch, h_masks := hm } hc (by dsimp only; omega)
      as ⟨w, x2, hw, b1, hx2, hb1⟩
    subst hx2
    step as ⟨hm', e1⟩
    step with vec_get h p (by omega) as ⟨y, hy⟩
    step with array_get y c (by simpa using hc') as ⟨u, hu⟩
    have hu' : Is u (H.getD ((16 * p.val + c.val) / 16) 0 (.ofNat 16 (16 * p.val + c.val))) := by
      have hy' : IsCoin y H[p.val] := by
        rw [hy, getElem!_pos _ _ (by omega)]
        exact (List.forall₂_iff_get.1 hH).2 p.val (by omega) hp
      rw [show (16 * p.val + c.val) / 16 = p.val by omega, List.getD_eq_getElem _ _ hp,
        show Fin.ofNat 16 (16 * p.val + c.val) = ⟨c.val, hc'⟩ from Fin.ext (by simp; omega), hu]
      exact Holds.ofFn_get hy' ⟨c.val, hc'⟩
    step with sub_is hu' hm1 as ⟨u1, hu1⟩
    step with sub_is hu1 hw as ⟨u2, hu2⟩
    step as ⟨vals', e2⟩
    refine ⟨_, rfl, a1, b1, hm', vals', rfl, by omega, by omega, e1 ▸ holds_range_push d3 ?_, e2 ▸ holds_range_push d4 ?_⟩
    · rw [d1] at hm1; exact hm1
    · rw [d1, d2] at hu2; exact hu2
  · rintro it it' _ e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop0_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
theorem fold_shows_loop0_spec {τ cv : ℕ → Fq} {nr nc : ℕ} {H : List (Ext Fq)} (x : engine.Helper P) (ch) (hm h vals) (n : Usize)
    (hr : Holds x.randoms.val ((List.range nr).map τ)) (hc : Holds x.covers.val ((List.range nc).map cv)) (hH : Coins h.val H)
    (hn : n.val = H.length) (h1 : x.at_random.val + 16 * H.length ≤ nr) (h2 : x.at_cover.val + 16 * H.length ≤ nc)
    (h3 : nr < 2 ^ 32) (h4 : nc < 2 ^ 32) (e1 : hm.val = []) (e2 : vals.val = []) :
    engine.Helper.fold_shows_loop0 I ⟨0#usize, n⟩ x.id x.m x.shape x.keys x.kid x.task x.nonce x.step x.program x.view x.rid x.dg x.own x.fresh x.randoms x.covers x.at_random x.at_cover x.pending x.pending_masks x.log x.plan x.u x.v x.z ch x.gamma x.last_coin hm x.tested x.sent h vals ⦃ r => ∃ a b hm' vals',
      r = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧
      a.val = x.at_random.val + 16 * H.length ∧ b.val = x.at_cover.val + 16 * H.length ∧
      Holds hm'.val ((List.range (16 * H.length)).map fun t => τ (x.at_random.val + t)) ∧
      Holds vals'.val ((List.range (16 * H.length)).map fun t =>
        H.getD (t / 16) 0 (.ofNat 16 t) - τ (x.at_random.val + t) - cv (x.at_cover.val + t)) ⦄ := by
  unfold engine.Helper.fold_shows_loop0
  refine index_loop _ (fun p s => ∃ a b hm' vals', s = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * p) a b hm' vals') _ _ _ _ (by simp)
    ⟨x.at_random, x.at_cover, hm, vals, rfl, rfl, rfl, by simp [e1, Holds, nats], by simp [e2, Holds, nats]⟩ ?_ ?_
  · rintro p it it' _ hp e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop0.body, e, bind_tc_ok]
    refine WP.spec_bind (fold_inner0 I x ch a b hm h vals p hr hc hH (by omega) h1 h2 h3 d) ?_
    rintro _ ⟨a, b, hm, vals, rfl, d⟩
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
  · rintro it it' _ e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop0.body, e, bind_tc_ok]
    rw [hn] at d
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
theorem fold_inner1 {τ cv : ℕ → Fq} {nr nc : ℕ} {H : List (Ext Fq)} (x : engine.Helper P) (ch) (a b : Usize) (hm h vals) (p : Usize)
    (hr : Holds x.randoms.val ((List.range nr).map τ)) (hc : Holds x.covers.val ((List.range nc).map cv)) (hH : Coins h.val H)
    (hp : p.val < H.length) (h1 : x.at_random.val + 16 * H.length ≤ nr) (h2 : x.at_cover.val + 16 * H.length ≤ nc)
    (h3 : nr < 2 ^ 32) (h0 : Done τ cv H x.at_random.val x.at_cover.val (16 * p.val) a b hm vals) :
    engine.Helper.fold_shows_loop1_loop0 I ⟨0#usize, 16#usize⟩ x.id x.m x.shape x.keys x.kid x.task x.nonce x.step x.program x.view x.rid x.dg x.own x.fresh x.randoms x.covers a b x.pending x.pending_masks x.log x.plan x.u x.v x.z ch x.gamma x.last_coin hm x.tested x.sent h vals p ⦃ r => ∃ a b hm' vals',
      r = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * (p.val + 1)) a b hm' vals' ⦄ := by
  have := Wide.max
  have hl := hH.length
  unfold engine.Helper.fold_shows_loop1_loop0
  refine index_loop _ (fun c s => ∃ a b hm' vals', s = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * p.val + c) a b hm' vals') _ _ _ _ (by simp)
    ⟨a, b, hm, vals, rfl, h0⟩ ?_ ?_
  · rintro c it it' _ hc' e ⟨a, b, hm, vals, rfl, d1, d2, d3, d4⟩
    have hc' : c.val < 16 := hc'
    have l1 : hm.val.length = 16 * p.val + c.val := by simpa using d3.length
    have l2 : vals.val.length = 16 * p.val + c.val := by simpa using d4.length
    simp only [engine.Helper.fold_shows_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with take_random_spec I { x with at_random := a, at_cover := b, chunk := ch, h_masks := hm } hr (by dsimp only; omega)
      as ⟨m, x1, hm1, a1, hx1, ha1⟩
    subst hx1
    step with take_cover_spec I { x with at_random := a1, at_cover := b, chunk := ch, h_masks := hm } hc (by dsimp only; omega)
      as ⟨w, x2, hw, b1, hx2, hb1⟩
    subst hx2
    step as ⟨hm', e1⟩
    step with vec_get h p (by omega) as ⟨y, hy⟩
    step with array_get y c (by simpa using hc') as ⟨u, hu⟩
    have hu' : Is u (H.getD ((16 * p.val + c.val) / 16) 0 (.ofNat 16 (16 * p.val + c.val))) := by
      have hy' : IsCoin y H[p.val] := by
        rw [hy, getElem!_pos _ _ (by omega)]
        exact (List.forall₂_iff_get.1 hH).2 p.val (by omega) hp
      rw [show (16 * p.val + c.val) / 16 = p.val by omega, List.getD_eq_getElem _ _ hp,
        show Fin.ofNat 16 (16 * p.val + c.val) = ⟨c.val, hc'⟩ from Fin.ext (by simp; omega), hu]
      exact Holds.ofFn_get hy' ⟨c.val, hc'⟩
    step with sub_is hu' hm1 as ⟨u1, hu1⟩
    step with sub_is hu1 hw as ⟨u2, hu2⟩
    step as ⟨vals', e2⟩
    refine ⟨_, rfl, a1, b1, hm', vals', rfl, by omega, by omega, e1 ▸ holds_range_push d3 ?_, e2 ▸ holds_range_push d4 ?_⟩
    · rw [d1] at hm1; exact hm1
    · rw [d1, d2] at hu2; exact hu2
  · rintro it it' _ e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop1_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
theorem fold_shows_loop1_spec {τ cv : ℕ → Fq} {nr nc : ℕ} {H : List (Ext Fq)} (x : engine.Helper P) (ch) (hm h vals) (n : Usize)
    (hr : Holds x.randoms.val ((List.range nr).map τ)) (hc : Holds x.covers.val ((List.range nc).map cv)) (hH : Coins h.val H)
    (hn : n.val = H.length) (h1 : x.at_random.val + 16 * H.length ≤ nr) (h2 : x.at_cover.val + 16 * H.length ≤ nc)
    (h3 : nr < 2 ^ 32) (h4 : nc < 2 ^ 32) (e1 : hm.val = []) (e2 : vals.val = []) :
    engine.Helper.fold_shows_loop1 I ⟨0#usize, n⟩ x.id x.m x.shape x.keys x.kid x.task x.nonce x.step x.program x.view x.rid x.dg x.own x.fresh x.randoms x.covers x.at_random x.at_cover x.pending x.pending_masks x.log x.plan x.u x.v x.z ch x.gamma x.last_coin hm x.tested x.sent h vals ⦃ r => ∃ a b hm' vals',
      r = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧
      a.val = x.at_random.val + 16 * H.length ∧ b.val = x.at_cover.val + 16 * H.length ∧
      Holds hm'.val ((List.range (16 * H.length)).map fun t => τ (x.at_random.val + t)) ∧
      Holds vals'.val ((List.range (16 * H.length)).map fun t =>
        H.getD (t / 16) 0 (.ofNat 16 t) - τ (x.at_random.val + t) - cv (x.at_cover.val + t)) ⦄ := by
  unfold engine.Helper.fold_shows_loop1
  refine index_loop _ (fun p s => ∃ a b hm' vals', s = (x.id, x.m, x.shape, x.keys, x.kid, x.task, x.nonce, x.step, x.program, x.view, x.rid, x.dg, x.own, x.fresh, x.randoms, x.covers, a, b, x.pending, x.pending_masks, x.log, x.plan, x.u, x.v, x.z, ch, x.gamma, x.last_coin, hm', x.tested, x.sent, vals') ∧ Done τ cv H x.at_random.val x.at_cover.val (16 * p) a b hm' vals') _ _ _ _ (by simp)
    ⟨x.at_random, x.at_cover, hm, vals, rfl, rfl, rfl, by simp [e1, Holds, nats], by simp [e2, Holds, nats]⟩ ?_ ?_
  · rintro p it it' _ hp e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop1.body, e, bind_tc_ok]
    refine WP.spec_bind (fold_inner1 I x ch a b hm h vals p hr hc hH (by omega) h1 h2 h3 d) ?_
    rintro _ ⟨a, b, hm, vals, rfl, d⟩
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
  · rintro it it' _ e ⟨a, b, hm, vals, rfl, d⟩
    simp only [engine.Helper.fold_shows_loop1.body, e, bind_tc_ok]
    rw [hn] at d
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b, hm, vals, rfl, d⟩
end Refine.GyreHelpedBatch
