import Refine.NunatakCores.Proof.Batch.Terms.Slots
/-! # The sides of the ties -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
theorem Terms.less_shared (z : zeroize.Zeroizing (alloc.vec.Vec U32)) (reply : Slice U32) {n : ℕ} {f g : ℕ → Fq} (h : At reply.val n f)
    (h1 : At z.val.val n g) : batch.Batch.sides_loop0 ⟨0#usize, reply.len⟩ z reply ⦃ r => At r.val.val n fun i => f i - g i ⦄ := by
  have hn := h.1
  unfold batch.Batch.sides_loop0
  refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec U32)) => At x.val.val n fun i => if i < k then f i - g i else g i)
    _ _ _ _ (by simp) (h1.congr (by simp)) ?_ ?_
  · intro l it it' x hl e hx
    have hl : l.val < n := by simpa [hn] using hl
    have hx1 := hx.1
    unfold batch.Batch.sides_loop0.body
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    obtain ⟨u1, u2⟩ := hx.get (i := l.val) (hi := by omega)
    obtain ⟨w1, w2⟩ := h.get (i := l.val) (hi := by omega)
    refine spec_bind (Mldsa.sub_spec w u (hw ▸ w1) (hu ▸ u1)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (hx.set t1 t2).congr fun k _ => ?_
    by_cases c : k = l.val
    · rw [if_pos c, if_pos (by omega), hw, w2, hu, u2, if_neg (by omega), c]
    · rw [if_neg c]; split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.Batch.sides_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_pos (by simpa [hn] using hi)⟩

variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
theorem sides_spec (W : Words64) (h : Prepares sh b y) (e : sides sh.group.profile y = .ok y') :
    batch.Batch.sides b sh.group.profile ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  simp only [sides, bind_ok, pure_ok, need_ok] at e
  obtain ⟨_, ls, v, ev, x', ex, rfl⟩ := e
  have L := h.layout.2
  have hp := L.row
  have hf := L.from_length
  have hb := hp.block_eq
  have sl := L.slots.1
  have lc := h.core.2
  unfold batch.Batch.sides
  rw [h.layout.1]
  refine spec_bind (shown_q_spec (h.live W) y.layout.difference.2 ev) fun s ⟨s1, s2⟩ => ?_
  have lv : v.length = y.shared.length := by rw [← s1.length, s2, ls, lc]
  refine spec_bind (less_shared _ s s1.at (lv ▸ h.joint.2.1.at)) fun z hz => ?_
  have hz : HoldsQ z.val.val (minus v y.shared) := hz.holds (by simp [lv]) fun i hi => minus_get _ _ hi (by omega)
  have lz : z.val.val.length = attempts y.order * 1536 := by rw [hz.length, minus_length, lv, ls, lc, min_self]
  refine spec_bind (Pₘ := fun r => Live r x' ∧ Still y.x x') ?_ fun r ⟨r1, r2⟩ => spec_bind (wipe _) fun z1 h1 => (spec_ok _).2 ⟨?_, rfl, rfl, r2⟩
  · unfold batch.Batch.sides_loop1
    refine each_loop _ (fun _ r a => Live r a ∧ Still y.x a) _ _ _ ex ⟨h.live W, .refl _⟩ ?_ ?_
    · rintro i it it' r a a' hi e ⟨La, Sa⟩ ea
      have Lo := L.lower hi
      unfold batch.Batch.sides_loop1.body
      simp only [e, bind_tc_ok]
      refine spec_bind (slot_at_in i (by omega)) fun l hl => ?_
      subst hl
      split
      · rename_i c
        simp only [c, pure_ok] at ea
        exact (spec_ok _).2 ⟨_, rfl, ea ▸ La, ea ▸ Sa⟩
      · rename_i t c
        simp only [c] at ea
        simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        refine spec_bind (block_spec hp) fun n hn => spec_bind (slot_at_in i (by omega)) fun l hl => ?_
        subst hl
        refine spec_bind (runs_at_in Lo 1#usize (by simp)) fun rs hrs => ?_
        refine spec_bind (gather_slot_in W core.marker.CopyU32 (fun _ => rfl) hp z.val.deref n rs (.inr hn) hi (by rw [hrs, hn]; rfl)
          (by rw [deref_val, lz]; omega)) fun part hpart => ?_
        rw [deref_val, hn] at hpart
        refine spec_bind (give_q_spec La t.side part ea (hpart ▸ Terms.HoldsQ.toSlot hz) ?_) fun r' hr' =>
          (spec_ok _).2 ⟨_, rfl, hr', Sa.trans (give_still ea)⟩
        rw [hpart, toSlot_length_in, lz, ← hb.1, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
        simp [lanes, placesIn, size]
    · rintro it it' r e hr
      unfold batch.Batch.sides_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · have g := h.with r1 r2
    exact ⟨g.run, ⟨rfl, g.layout.2⟩, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks,
      ⟨h.joint.1, ⟨by rw [h1]; nofun, by rw [h1]; rfl⟩, h.joint.2.2⟩, h.difference⟩

end Refine.NunatakCores.Prep
