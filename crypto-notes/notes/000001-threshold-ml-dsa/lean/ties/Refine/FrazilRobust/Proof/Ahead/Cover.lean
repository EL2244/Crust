import Refine.FrazilRobust.Proof.Ahead.End
/-! # The wire that covers o -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits)
open Refine.Frazil.Batch (at_vec numbers packedBits wide_spec public_wide_spec public_bits_spec add_low_spec place_lt planes_full shl_spec lend)
open Refine.Frazil.Proof (CIRCLE_val)
open Refine.SeedEngine.Proof (two_pow_G)
open Refine.SeedEngine.Proof.Gr (nats_at cast_mod)
open Refine.SeedEngine.Proof.Roots (sget)

theorem unmasked_spec (kits : Slice draw.OfKit) (κ s m count : Usize) (hs : s.val < κ.val) (hm : m.val ≤ 8) (hk : kits.val.length ≤ 512)
    (hc : count.val = inSlotOf kits.val.length κ.val s.val) : ahead.unmasked kits (κ, s) m count ⦃ v => v.val.val.length = m.val * count.val ∧
      ∀ i < count.val, laneG m.val 64 count.val v.val.val i = -along (genG m.val 64) m.val ((nats kits.val[κ.val * i + s.val]!.scaled.val)[·]!) ⦄ := by
  have := slot_le kits.val.length κ.val s.val (by omega)
  have := usize_big
  have : m.val * count.val ≤ 8 * 512 := Nat.mul_le_mul hm (by omega)
  unfold ahead.unmasked ahead.unmasked_loop
  simp only [uncurry_apply_pair, wrap_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨z, hz, lz⟩
  step as ⟨n', hn'⟩
  refine write_loop _ (fun v : zeroize.Zeroizing (alloc.vec.Vec U64) => v.val.val) (fun _ _ => True) (fun j (x : U64) =>
    x.val = (2 ^ 64 - (nats kits.val[κ.val * (j % count.val) + s.val]!.scaled.val)[j / count.val]!) % 2 ^ 64) _ _ _ (by scalar_tac) trivial ?_ ?_
  · rintro i it it' v hi e - l -
    have c0 : 0 < count.val := Nat.pos_of_ne_zero fun c => by rw [hn', c] at hi; omega
    have in1 := slot_lt hs (hc ▸ Nat.mod_lt i.val c0)
    have in2 : i.val / count.val < m.val := (Nat.div_lt_iff_lt_mul c0).2 (hn' ▸ hi)
    simp only [ahead.unmasked_loop.body, e, bind_tc_ok, uncurry_apply_pair, rewrap_eq, lift_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [sget kits i3 (by scalar_tac), bind_tc_ok, SeedEngine.Proof.Gr.aget _ i4 (by scalar_tac), bind_tc_ok]
    step as ⟨x, hx⟩
    simp only [mut_eq v.val i (by scalar_tac), bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, x, rfl, by simp, by rw [hx, nats_at, h4, h3, h2, h1]; simp⟩
  · rintro it it' v e - l p
    simp only [ahead.unmasked_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by scalar_tac, fun i hi => ?_⟩
    simp only [laneG, along, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have two : (2 : GR m.val 64) ^ 64 = 0 := two_pow_G _ le_rfl
    rw [nats_at, p _ (hn' ▸ place_lt (Finset.mem_range.1 hc) hi), cast_mod two, Nat.mul_comm c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero, nats_at, Nat.cast_sub (by scalar_tac), Nat.cast_pow, Nat.cast_ofNat, two]
    ring

theorem weighed_spec (l : Kits) (i : Usize) (h1 : l.circle.val.length = 22) (h2 : l.low.val.length = 15) (hi : i.val < (weighedLifts l).length) :
    batch.weighed l i ⦃ a w => a = (weighedLifts l)[i.val].1 ∧ w.val = (weighedLifts l)[i.val].2.val ⦄ := by
  have c22 := CIRCLE_val
  have hi' : i.val < 37 := by simpa [weighedLifts, h1, h2] using hi
  have two (k : ℕ) (hk : k < 64) : ((2 : Zn 64) ^ k).val = 2 ^ k := by
    rw [show (2 : Zn 64) ^ k = (2 ^ k : ℕ) by simp, ZMod.val_cast_of_lt (Nat.pow_lt_pow_right one_lt_two hk)]
  unfold batch.weighed
  split
  · have c : i.val < 22 := by scalar_tac
    rw [at_vec _ i (by omega), bind_tc_ok]
    refine spec_bind (shl_spec i (by omega)) fun w hw => (spec_ok _).2 ?_
    simp only [weighedLifts, List.getElem_append_left (show i.val < (l.circle.val.mapIdx _).length by simp; omega), List.getElem_mapIdx]
    exact ⟨rfl, hw.trans (two _ (by omega)).symm⟩
  · have c : 22 ≤ i.val := by scalar_tac
    step as ⟨j, hj⟩
    rw [get_eq _ j (by omega), bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (shl_spec k (by omega)) fun w hw => ?_
    step as ⟨u, hu⟩
    simp only [weighedLifts, List.getElem_append_right (show (l.circle.val.mapIdx _).length ≤ i.val by simp; omega), List.getElem_mapIdx,
      List.length_mapIdx, h1]
    refine ⟨by congr 1; omega, ?_⟩
    rw [hu, hw, ZMod.neg_val', two _ (by omega), show k.val = i.val - 22 by omega]

variable [X : Ext] [L : Laws]
theorem add_lift_spec (r : Run) (a : Lift) (w : U64) (sum : Slice U64) {m count} (hm : Degree m) (hc : 0 < count) (hw : HasWide r m count a.drawn)
    (hl : Lifted r.store.publics.val.length (heardIn r.store.publics) count a) (hs : sum.val.length = m * count) :
    ahead.add_lift r a w sum ⦃ out => out.val.length = m * count ∧
      ∀ i < count, laneG m 64 count out.val i = laneG m 64 count sum.val i + (w.val : GR m 64) * liftedAt r m count a i ⦄ := by
  unfold ahead.add_lift
  refine spec_bind (wide_spec r a.drawn hw.1) fun d hd => ?_
  have ld : d.val.length = m * count := hd ▸ hw.2
  obtain ⟨drawn, _ | u, kept⟩ := a
  · exact spec_mono (add_low_spec sum d w hs ld) fun out h => ⟨h.1, fun i hi => by rw [h.2 64 le_rfl i hi, hd]; rfl⟩
  obtain ⟨h1, h2⟩ := hl.1 u rfl
  simp only [heardIn, word_self] at h2
  have even (θ : ℕ) : θ / 2 * 2 = θ - θ % 2 := by omega
  rcases kept with _ | k
  · refine spec_bind (public_wide_spec r u h1) fun s es => ?_
    have ls : s.val.length = count := es ▸ h2
    refine spec_mono (L.even m hm sum d s none w (by omega) (ls ▸ hs) (ls ▸ ld) (by simp)) fun out h => ⟨h.1.trans hs, fun i hi => ?_⟩
    have := h.2 64 (by simp) le_rfl i (ls ▸ hi)
    rw [ls] at this
    rw [this, hd, es, even]; simp [liftedAt, heardIn, keptBit]
  · obtain ⟨h3, h4⟩ := hl.2 k rfl
    simp only [heardIn, word_self] at h4
    refine spec_bind (public_wide_spec r u h1) fun s es => spec_bind (public_bits_spec r k h3) fun e ee => ?_
    have ls : s.val.length = count := es ▸ h2
    refine spec_mono (L.even m hm sum d s (some e) w (by omega) (ls ▸ hs) (ls ▸ ld) (by rintro _ ⟨⟩; rw [ls, ee]; exact h4))
      fun out h => ⟨h.1.trans hs, fun i hi => ?_⟩
    have := h.2 64 (by simp) le_rfl i (ls ▸ hi)
    rw [ls] at this
    rw [this, hd, es, even]; simp [liftedAt, heardIn, keptBit, ee]

theorem add_lifts_spec (r : Run) (l : Kits) (sum : Slice U64) {m count} (hm : Degree m) (hc : 0 < count) (h1 : l.circle.val.length = 22)
    (h2 : l.low.val.length = 15) (hl : ∀ a ∈ l.circle.val ++ l.low.val,
      HasWide r m count a.drawn ∧ Lifted r.store.publics.val.length (heardIn r.store.publics) count a) (hs : sum.val.length = m * count) :
    ahead.add_lifts r l sum ⦃ out => out.val.length = m * count ∧ ∀ i < count, laneG m 64 count out.val i =
      laneG m 64 count sum.val i + ((weighedLifts l).map fun a => (a.2.val : GR m 64) * liftedAt r m count a.1 i).sum ⦄ := by
  have len : (weighedLifts l).length = 37 := by simp [weighedLifts, h1, h2]
  have := usize_big
  unfold ahead.add_lifts ahead.add_lifts_loop
  step as ⟨n, hn⟩
  have hn : n.val = 37 := by scalar_tac
  refine index_loop _ (fun k (out : Slice U64) => out.val.length = m * count ∧ ∀ i < count, laneG m 64 count out.val i =
      laneG m 64 count sum.val i + (((weighedLifts l).take k).map fun a => (a.2.val : GR m 64) * liftedAt r m count a.1 i).sum) _ _ _ _ (by simp)
    ⟨hs, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lv, p⟩
    simp only [ahead.add_lifts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (weighed_spec l i h1 h2 (by omega)) fun ⟨a, w⟩ ⟨ha, hw⟩ => ?_
    have mem : a ∈ l.circle.val ++ l.low.val := by
      have : a ∈ (weighedLifts l).map (·.1) := ha ▸ List.mem_map_of_mem (List.getElem_mem _)
      rwa [show (weighedLifts l).map (·.1) = l.circle.val ++ l.low.val by
        simp only [weighedLifts, List.map_append]; congr 1 <;> exact List.ext_getElem (by simp) (by simp)] at this
    refine spec_bind (add_lift_spec r a w v hm hc (hl a mem).1 (hl a mem).2 lv) fun out ⟨lo, q⟩ => (spec_ok _).2 ⟨_, rfl, lo, fun j hj => ?_⟩
    rw [q j hj, p j hj, Batch.take_next _ (show i.val < _ by omega), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ← ha, ← hw, add_assoc]
  · rintro it it' v e ⟨lv, p⟩
    simp only [ahead.add_lifts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, lv, by rwa [List.take_of_length_le (by omega)] at p⟩

omit X L in
theorem node_eq (G : seed_engine.program.Plan) (w : Usize) (h : w.val < G.nodes.val.length) :
    seed_engine.program.Plan.ready G w = ok (SeedEngine.Batch.node G w.val).ready ∧ seed_engine.program.Plan.count G w = ok (SeedEngine.Batch.node G w.val).count := by
  have e : SeedEngine.Batch.node G w.val = G.nodes.val[w.val] := by unfold SeedEngine.Batch.node; exact getElem!_pos ..
  simp only [seed_engine.program.Plan.ready, seed_engine.program.Plan.count, at_vec _ w h, bind_tc_ok, e, and_self]

theorem cover_slot_spec {b : Bench} {p} (R : Row p b.holder.keys.terms) (N : Counts p b.work.source) (m s : Usize) (hm : m.val = b.degree) (r : Run) (l : Kits)
    (hs : s.val < min b.work.source.slots.val b.work.source.order.kits.val) (h1 : l.circle.val.length = 22) (h2 : l.low.val.length = 15) (t : Bench) :
    Follows (Ahead.cover_slot b.work m r l s) (fun r' x => x = (.ok r', t)) (covers b r (l, s.val)) t := by
  unfold covers Ahead.cover_slot phaseOf
  refine .ask fun φ e => .demand fun c => ?_
  simp only [e, bind_tc_ok, phase_eq, done_eq, plan_eq, node_eq _ _ c, unwrap_eq, rewrap_eq, uncurry_apply_pair, take_vec, decide_eq_true_eq]
  by_cases c1 : φ = .Working
  swap; · rw [if_neg c1, if_neg (c1 ·.1)]; exact .pure ((spec_ok _).2 rfl)
  by_cases c2 : r.done = (SeedEngine.Batch.node r.plan l.covered.val).ready
  swap; · rw [if_pos c1, if_neg c2, if_neg (c2 ·.2)]; exact .pure ((spec_ok _).2 rfl)
  rw [if_pos c1, if_pos c2, if_pos ⟨c1, c2⟩]
  refine .demand fun ⟨d1, d2, d3⟩ => ?_
  have deg : b.degree = deg p := R.deg
  have := R.m; have := N.kits
  have pos : 0 < inSlotOf b.work.source.order.kits.val b.work.source.slots.val s.val := Nat.div_pos (by omega) N.slots.1
  refine .step (unmasked_spec _ _ s m _ (by omega) (by omega) (by simp; omega) (by simpa [d2] using d1)) fun z ⟨lz, hz⟩ => ?_
  refine .step (lend z.val) fun ⟨v, back⟩ ⟨ev, eb⟩ => ?_
  rw [d1, hm] at lz hz
  refine .step (add_lifts_spec r l v (deg ▸ R.degree) pos h1 h2 d3 (ev ▸ lz)) fun out ⟨lo, ho⟩ => .tail (.ask fun r' e => .pure ?_)
  rw [wordsOf_of (v := back out) (planes_full (deg ▸ R.degree) (by rw [eb, lo]) fun i hi => by
    rw [eb, ho i hi, ev, hz i hi, deref_val]; ring)] at e
  rw [e]; exact (spec_ok _).2 rfl

theorem cover_spec {b : Bench} {p} (R : Row p b.holder.keys.terms) (N : Counts p b.work.source) (r : Run) {Y : Layout} (S : Shaped b.work.source Y) (t : Bench) :
    Follows (Ahead.cover b.work b.holder r Y) (fun r' x => x = (.ok r', t)) (Y.kits.val.zipIdx.foldlM (covers b) r) t := by
  unfold Ahead.cover Ahead.cover_loop
  refine .step (small_m R) fun e he => .fold _ _ _ (fun _ c x => x = (.ok c, t)) _ _ _ (by simp) rfl ?_ (by rintro _ _ _ _ _ _ _ _ ⟨⟩) ?_
  · rintro i it it' c _ _ hi en ⟨⟩
    have hi : i.val < Y.kits.val.length := by simpa using hi
    have z := S.kits _ (List.getElem_mem hi)
    simp only [Ahead.cover_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_vec _ i hi, List.getElem_zipIdx, Nat.zero_add]
    exact .last (cover_slot_spec R N e.m i (he.trans R.deg.symm) c _ (S.slots.2 ▸ hi) z.1 z.2.1 t) fun y _ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' c _ en rfl
    simp only [Ahead.cover_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

end Refine.FrazilRobust.Proof.Ahead
