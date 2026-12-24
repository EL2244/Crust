import Refine.Serac.Proof.Attempts.Mild
/-! # The low bits of J' -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.NunatakCores.Prep (nats_toSlot toSlot_length)
variable {r r' : run.Run} {c : nunatak_cores.profile.Profile}

theorem reveal_bit {u : Public} {l : List ℕ} {b : ℕ} {a} (h : reveal u (l.map (·.testBit b)) r = some (a, r')) (v : alloc.vec.Vec U64)
    (hv : BitOf v.val b l) : run.Run.give_public r u v = ok r' :=
  give_public_eq h v (by simpa using hv.1) fun i hi => by
    rw [hv.2, List.getElem_map, getElem!_pos l i (by simpa using hi)]
theorem digits_spec (W : Words64) (hc : Cores c) (hm : c.middle.val ≤ 32) {s : ℕ} (hs : s < c.slots.val) (l : Slot) (J : Slice U32) {u}
    (hr : pairs l.runs.val[1]! = runs c (block c) s) (hj : l.j.val.length = c.middle.val) (hJ : J.val.length < 2 ^ 20)
    (h : (l.j.val.zipIdx.forM fun u => reveal u.1 ((toSlot c (block c) s (nats J.val)).map (·.testBit u.2))) r = some (.ok u, r')) :
    attempts.digits r c l J ⦃ x => x = r' ⦄ := by
  unfold attempts.digits
  refine spec_bind (block_spec' hc) fun n hn => spec_bind (runs_one l) fun v hv => ?_
  refine spec_bind (gather_slot W hc hs J n v hn (hv ▸ hr) (by omega)) fun g hg => ?_
  have lg : g.val.length ≤ J.val.length := by
    rw [hg, toSlot_length]
    exact (Nat.mul_le_mul_left _ (inSlot_length ..)).trans (Nat.div_mul_le_self ..)
  refine spec_bind (planes_spec W g.deref c.middle (by rw [deref_val]; omega) hm) fun d ⟨d1, d2⟩ => ?_
  have eg : nats g.val = toSlot c (block c) s (nats J.val) := by rw [hg, nats_toSlot]
  have hd : Left d.val c.middle.val 0 (toSlot c (block c) s (nats J.val)) := .of d1 (by rw [← eg]; simpa [deref_val] using d2)
  unfold attempts.digits_loop
  refine loop_each _ _ _ (fun e x a => x.1 = a ∧ Left x.2.val c.middle.val e (toSlot c (block c) s (nats J.val))) _ _ _ hj.symm h ⟨rfl, hd⟩ ?_ ?_
  · rintro e he it it' ⟨x, d⟩ a a' nx ⟨rfl, h3⟩ ea
    have ld := h3.1
    simp only [attempts.digits_loop.body, nx, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨w, ew⟩
    step as ⟨z, back, ez, eb⟩
    dsimp only at ea
    rw [← ew] at ea
    rw [reveal_bit ea z (ez ▸ h3.2 _ (by dsimp only; omega) le_rfl), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact h3.set (by omega) _
  · rintro it it' ⟨x, d⟩ nx ⟨h1, -⟩
    simp only [attempts.digits_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem reads_reply (sh L n) : Reads (reply sh L n) :=
  (reads_told _).then fun _ => (reads_residues _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem mild_digits (sh L y) : Mild (digits sh L y) := Reads.mild (reads_reply _ _ _) fun _ => .forM fun _ => .forM fun _ => mild_reveal _ _
theorem vals_res {v : List U32} (h : Red v) : (v.map res).map ZMod.val = nats v := by
  rw [List.map_map, nats]
  exact List.map_congr_left fun a ha => ZMod.val_natCast_of_lt (h a ha)
theorem rounded_spec (W : Words64) {sh : key.Share} {y : State} (b : attempts.Batch) {u} (hp : Row sh.group.profile)
    (hL : Shaped sh.group.profile y.carried b.layout) (hn : y.count sh.group.profile ≤ 128) (h : digits sh b.layout y b.run = some (.ok u, r')) :
    attempts.Batch.rounded b sh.group.profile.cores ⦃ b' => b' = { b with run := r' } ⦄ := by
  obtain ⟨J, hJ, h⟩ := (reads_reply _ _ _).bind h
  obtain ⟨x, hx, hJ⟩ := (reads_told _).bind hJ
  obtain ⟨z, hz, hJ⟩ := (reads_residues _).bind hJ
  obtain ⟨⟨lz, -⟩, hJ⟩ := need_bind hJ
  cases pure_some hJ
  obtain ⟨v, ev, -, -, rv, rfl⟩ := residues_some hz
  rw [vals_res rv] at h
  rw [List.length_map] at lz
  have f := hp.fields
  unfold attempts.Batch.rounded
  have ep := public_residues_eq hx ev
  simp only [unc, ep, bind_tc_ok]
  step as ⟨J, eJ⟩
  have eJ : J.val = v.val := by rw [← deref_val v, eJ]; rfl
  refine spec_bind (Pₘ := fun x => x = r') ?_ fun x hx => by rw [hx]; exact (spec_ok _).2 rfl
  unfold attempts.Batch.rounded_loop
  refine loop_each _ _ _ (fun _ x a => x = a) _ _ _ hL.slots.1.symm h rfl ?_ ?_
  · rintro s hs it it' x _ a' nx rfl ea
    obtain ⟨k1, -, -, -, -, -, k2, -⟩ := hL.slots.2 s.val hs
    simp only [attempts.Batch.rounded_loop.body, nx, bind_tc_ok]
    step as ⟨l, el⟩
    subst el
    refine spec_bind (digits_spec W hp.cores (by omega) (hs.trans_eq hL.slots.1) _ J.deref k1 k2 (by rw [deref_val, eJ]; omega)
      (by rw [deref_val, eJ]; exact ea)) fun x' hx' => by simp [hx']
  · rintro it it' x nx h
    simp only [attempts.Batch.rounded_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Serac.Proof.Step
