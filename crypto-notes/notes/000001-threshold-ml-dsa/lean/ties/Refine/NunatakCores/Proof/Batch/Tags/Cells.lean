import Refine.NunatakCores.Proof.Batch.Tags.Slots
/-! # The difference and the bits of its cells -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open seed_engine (run.Run)
open Refine.SeedEngine.Batch.Proof (cell_spec)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : run.Run} {x x' : Party}

/-- Shows the bits of some numbers, digit by digit. -/
theorem reveal_all (L : Live r x) (j : alloc.vec.Vec seed_engine.program.Public) (digits : alloc.vec.Vec (alloc.vec.Vec U64)) (m : Usize)
    {l : List ℕ} (hj : j.val.length = m.val) (hd : digits.val.length = m.val) (hb : ∀ i (h : i < digits.val.length), BitOf digits.val[i].val i l)
    (e : each m.val x (fun x i => reveal x (nats j.val)[i]! i l) = .ok x') :
    batch.Batch.cells_loop0_loop0 ⟨0#usize, m⟩ r j digits ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  unfold batch.Batch.cells_loop0_loop0
  refine each_loop _ (fun i s a => Live s.1 a ∧ Still x a ∧ s.2.val.length = m.val ∧ ∀ k, i ≤ k → s.2.val[k]? = digits.val[k]?) _ m (r, digits) e
    ⟨L, .refl x, hd, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨r1, d⟩ a a' hi en ⟨L1, s1, l1, k1⟩ ea
    dsimp only at L1 l1 k1
    simp only [batch.Batch.cells_loop0_loop0.body, en, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (cell_spec j i (by omega)) fun u hu => ?_
    refine take_at d i (by omega) (f := fun c w => do let r2 ← run.Run.give_public r1 u c; ok (ControlFlow.cont (it', r2, w))) fun w wl wk => ?_
    have ed : d.val[i.val] = digits.val[i.val] := by
      have := k1 i.val le_rfl
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    rw [nats_get, ← hu] at ea
    refine spec_bind (reveal_spec L1 u _ ea (ed ▸ hb _ _)) fun r2 L2 => ?_
    exact (spec_ok _).2 ⟨_, rfl, L2, s1.trans (reveal_still ea), wl.trans l1, fun k hk => (wk k (by omega)).trans (k1 k (by omega))⟩
  · rintro it it' ⟨r1, d⟩ en ⟨L1, s1, -⟩
    simp only [batch.Batch.cells_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, L1, s1⟩

theorem cells_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (e : cells sh.group.profile (matrix sh.group) y = .ok y') :
    batch.Batch.cells b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  have H := h.layout.2
  have hp := H.row
  have h64 := H.accepts.2.1
  simp only [cells, reply, bind_ok, pure_ok] at e
  obtain ⟨rep, e1, x', e2, rfl⟩ := e
  unfold batch.Batch.cells
  rw [h.layout.1]
  refine spec_bind (shown_q_spec (h.live W) _ e1) fun s ⟨s1, s2⟩ => ?_
  have hg : b.g.val.length = attempts y.order * 1280 := by rw [← h.g.2.1, ← h.g.1, nats, List.length_map]
  refine spec_bind (differences_spec W sh.group s b.g.deref _ hs.group h64 s2 s1.1 (by rwa [deref_val])) fun d ⟨d1, _⟩ => ?_
  rw [deref_val] at d1
  have e3 : nats d.val = differences sh.group.profile (matrix sh.group) rep y.g := by rw [d1, s1.2, h.g.1]
  have dl : d.val.length = s.val.length := by
    have := congrArg List.length d1
    rw [nats, List.length_map] at this
    rw [this, differences]
    split
    · simp
    · simp only [List.length_mapIdx, plus_length, rounding_length, List.length_map, nats]
      rw [hg, s2, Nat.mul_div_cancel _ (by decide), min_self]
  refine spec_bind (nearest_spec _ s d.deref hp (by rwa [deref_val])) fun index hi => ?_
  rw [deref_val, e3, show nats s.val = rep.map ZMod.val by
    rw [← s1.2, List.map_map]; exact List.map_congr_left fun a ha => (ZMod.val_cast_of_lt (s1.1 a ha)).symm] at hi
  rw [← hi] at e2
  have il : index.val.length = s.val.length := by
    have := congrArg List.length hi
    rw [nats, List.length_map] at this
    rw [this, ← dl, ← e3, ← s1.2]
    split <;> simp [nats, dl]
  refine spec_bind (Pₘ := fun r' => Live r' x' ∧ Still y.x x') ?_ fun r' ⟨L', s'⟩ => ?_
  · unfold batch.Batch.cells_loop0
    refine each_loop _ (fun _ r a => Live r a ∧ Still y.x a) _ _ b.run e2 ⟨h.live W, .refl _⟩ ?_ ?_
    · rintro i it it' r1 a a' hi en ⟨L1, s1⟩ ea
      simp only [batch.Batch.cells_loop0.body, en, bind_tc_ok]
      refine spec_bind (slot_at H i hi) fun c hc => ?_
      subst hc
      refine spec_bind (block_spec hp) fun n hn => ?_
      refine spec_bind (runs_at H hi).2 fun v hv => ?_
      refine spec_bind (gather_slot_at W hp index.deref n v (.inr hn) hi (hn ▸ hv) (by rw [deref_val]; omega)) fun g hg => ?_
      rw [deref_val] at hg
      have gl : g.val.length < 2 ^ 32 := by
        have := congrArg List.length hg
        rw [toSlot_length_at, nats, nats, List.length_map, List.length_map] at this
        have h1 := Nat.mul_le_mul_left (index.val.length / n.val) (inSlot_length sh.group.profile n.val i.val)
        have h2 := Nat.div_mul_le_self index.val.length n.val
        omega
      refine spec_bind (planes_spec W g.deref _ (by rwa [deref_val]) (by have := hp.digits; omega)) fun ds ⟨q1, q2⟩ => ?_
      rw [deref_val] at q2
      rw [← hn, ← hg] at ea
      refine spec_bind (reveal_all L1 _ ds _ (H.upper hi).j.1 q1 (fun k hk => ?_) ea) fun r2 ⟨L2, t2⟩ =>
        (spec_ok _).2 ⟨_, rfl, L2, s1.trans t2⟩
      have := q2 (ds.val[k], k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
      exact ⟨by rw [this.1, nats, List.length_map], this.2⟩
    · rintro it it' r1 en ⟨L1, s1⟩
      simp only [batch.Batch.cells_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, L1, s1⟩
  · have k := h.with L' s'
    refine (spec_ok _).2 ⟨⟨k.run, ⟨rfl, k.layout.2⟩, k.rank, k.nonce, k.core, k.carried, k.g, k.own, k.masks, k.joint, e3⟩, rfl, rfl, s'⟩

end Refine.NunatakCores.Prep
