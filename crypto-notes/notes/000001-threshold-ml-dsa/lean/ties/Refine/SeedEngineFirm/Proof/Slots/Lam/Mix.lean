import Refine.SeedEngineFirm.Proof.Slots.Lam.Base
import Refine.SeedEngine.Proof.Ring.Pairs
/-! # Sums of blocks times weights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {n : ℕ} (h : n ≤ 32)
include h

theorem spread_weights (W : Words64) (w : Slice lam.Lam) (hw : w.val.length ≤ 8) (out : alloc.vec.Vec (Eight U32)) (ho : out.val = []) :
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0 ⟨0#usize, Slice.len w⟩ w out ⦃ r => r.val.length = w.val.length ∧
      ∀ l < 8, ∀ m < w.val.length, rd (ev (cell (w32 n) l) (genL n)) r.val m = rd (elL n) w.val m ⦄ := by
  unfold lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Eight U32)) => r.val.length = k ∧
    ∀ l < 8, ∀ m < k, rd (ev (cell (w32 n) l) (genL n)) r.val m = rd (elL n) w.val m) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro m it it' r hm e ⟨h1, h2⟩
    have hm : m.val < w.val.length := by simpa using hm
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at w m hm) fun a ha => read_el h a fun u eu => spec_bind (spread_ev (x := genL n) (laws32 h) u) fun s hs => ?_
    refine spec_bind (push_ok W r s (by omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, by simp [er, h1], fun l hl k hk => ?_⟩
    rw [er, rd_push]
    split
    · next c => rw [hs l hl, c, h1, ha.rd, ← eu]
    · exact h2 l hl k (by omega)
  · rintro it it' r e hr
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem gather (v : Slice lam.Lam) (size run m here : Usize) (part : alloc.vec.Vec (Eight U32)) (lp : part.val.length = 1) (h8 : here.val ≤ 8)
    (hv : m.val * size.val + 8 * run.val + here.val ≤ v.val.length) :
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0 ⟨0#usize, here⟩ v size part run m ⦃ r => r.val.length = 1 ∧
      ∀ l < here.val, rd (ev (cell (w32 n) l) (genL n)) r.val 0 = rd (elL n) v.val (m.val * size.val + 8 * run.val + l) ⦄ := by
  have := v.property
  unfold lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Eight U32)) => r.val.length = 1 ∧
    ∀ l < k, rd (ev (cell (w32 n) l) (genL n)) r.val 0 = rd (elL n) v.val (m.val * size.val + 8 * run.val + l)) _ _ _ _ (by simp) (by simp [lp]) ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_lend r 0#usize (by simp [h1])) ?_
    rintro ⟨a, back⟩ ⟨ha, eb⟩
    refine spec_bind (Usize.mul_spec (by omega)) fun i ei => spec_bind (Usize.mul_spec (by simp; omega)) fun i1 e1 => ?_
    have e1 : i1.val = 8 * run.val := e1
    refine spec_bind (Usize.add_spec (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun i3 e3 => ?_
    refine spec_bind (slice_at v i3 (by omega)) fun y hy => read_el h y fun u eu => ?_
    refine spec_bind (put_ev (φ := w32 n) (x := genL n) a k u) fun t ht => (spec_ok _).2 ⟨_, rfl, by simp [eb, h1], fun l hl => ?_⟩
    rw [eb, rd_set, if_pos ⟨rfl, by simp [h1]⟩, ht l (by omega), Nat.mod_eq_of_lt (by omega)]
    split
    · next c => rw [c, ← ei, ← e1, ← e2, ← e3, hy.rd, ← eu]
    · rw [← h2 l (by omega)]; exact (ha.rd _).symm
  · rintro it it' r e hr
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem weigh_blocks (v : Slice lam.Lam) (size run here stop : Usize) (ws : alloc.vec.Vec (Eight U32)) {ω : ℕ → Lam n} (lw : ws.val.length = stop.val)
    (hw : ∀ l < 8, ∀ m < stop.val, rd (ev (cell (w32 n) l) (genL n)) ws.val m = ω m) (room : lam.eight.Room U32) (hr : Roomy room)
    (sum : alloc.vec.Vec (Long U32)) (ls : sum.val.length = 1) (h0 : ∀ l < 8, rd (ev (cell (w32 n) l) (genL n)) sum.val 0 = 0)
    (part : alloc.vec.Vec (Eight U32)) (lp : part.val.length = 1) (h8 : here.val ≤ 8)
    (hv : (stop.val - 1) * size.val + 8 * run.val + here.val ≤ v.val.length) :
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0 ⟨0#usize, stop⟩ v size ws room sum part run here ⦃ room' r part' =>
      Roomy room' ∧ r.val.length = 1 ∧ part'.val.length = 1 ∧ ∀ l < here.val, rd (ev (cell (w32 n) l) (genL n)) r.val 0 =
        ∑ m ∈ range stop.val, ω m * rd (elL n) v.val (m * size.val + 8 * run.val + l) ⦄ := by
  unfold lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0
  refine index_loop _ (fun k (s : lam.eight.Room U32 × alloc.vec.Vec (Long U32) × alloc.vec.Vec (Eight U32)) => Roomy s.1 ∧ s.2.1.val.length = 1 ∧
    s.2.2.val.length = 1 ∧ ∀ l < here.val, rd (ev (cell (w32 n) l) (genL n)) s.2.1.val 0 =
      ∑ m ∈ range k, ω m * rd (elL n) v.val (m * size.val + 8 * run.val + l)) _ _ _ _ (by simp) ⟨hr, ls, lp, fun l hl => by simp [h0 l (by omega)]⟩ ?_ ?_
  · rintro m it it' ⟨room, s, p⟩ hm e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
    have : m.val * size.val ≤ (stop.val - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (gather h v size run m here p g3 h8 (by omega)) fun p1 hp => spec_bind (vec_lend s 0#usize (by simp [g2])) ?_
    rintro ⟨a, back⟩ ⟨ha, eb⟩
    refine spec_bind (vec_at ws m (by omega)) fun a1 h1 => spec_bind (vec_at p1 0#usize (by simp [hp.1])) fun a2 h2 => ?_
    refine spec_bind (room_add (laws32 h) (genL n) room g1 a a1 a2) ?_
    rintro ⟨room1, a3⟩ ⟨k1, k2⟩
    refine (spec_ok _).2 ⟨_, rfl, k1, by simp [eb, g2], hp.1, fun l hl => ?_⟩
    dsimp only
    rw [eb, rd_set, if_pos ⟨rfl, by simp [g2]⟩, k2 l (by omega), sum_range_succ, ← g4 l hl, ← hw l (by omega) m.val hm, ← hp.2 l hl, h1.rd,
      ← ha.rd (ev _ _), ← h2.rd (ev _ _)]
    rfl
  · rintro it it' ⟨room, s, p⟩ e hr
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem scatter (v : Slice lam.Lam) (run here : Usize) (part : alloc.vec.Vec (Eight U32)) (lp : part.val.length = 1) (h8 : here.val ≤ 8)
    (hv : 8 * run.val + here.val ≤ v.val.length) :
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1 ⟨0#usize, here⟩ v part run ⦃ r => r.val.length = v.val.length ∧ ∀ j, rd (elL n) r.val j =
      if 8 * run.val ≤ j ∧ j < 8 * run.val + here.val then rd (ev (cell (w32 n) (j - 8 * run.val)) (genL n)) part.val 0 else rd (elL n) v.val j ⦄ := by
  have := v.property
  unfold lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1
  refine spec_mono (put_loop (elL n) (·.val) _ (8 * run.val) (fun l => rd (ev (cell (w32 n) l) (genL n)) part.val 0) _ _ _ (by simp) hv ?_ ?_)
    fun r hr => by simpa using hr
  · intro l it it' t _ hl e lt _
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at part 0#usize (by simp [lp])) fun a ha => spec_bind (take_ev (x := genL n) (laws32 h) a l) fun u hu => ?_
    refine spec_bind (of_spec h u) fun y hy => spec_bind (Usize.mul_spec (by simp; omega)) fun i ei => ?_
    have ei : i.val = 8 * run.val := ei
    refine spec_bind (Usize.add_spec (by omega)) fun i1 e1 => spec_bind (slice_put t i1 y (by omega)) fun s es => ?_
    refine (spec_ok _).2 ⟨_, y, rfl, by rw [es, e1, ei], ?_⟩
    rw [hy, el32, hu, Nat.mod_eq_of_lt (by omega)]; exact (ha.rd _).symm
  · intro it it' t e
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem mix_spec (W : Words64) (v w : Slice lam.Lam) (size count : Usize) (h8 : w.val.length ≤ 8) (hc : count.val ≤ size.val)
    (hv : (w.val.length - 1) * size.val + count.val ≤ v.val.length) :
    lam.Lam.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r => r.val.length = v.val.length ∧ ∀ j, rd (elL n) r.val j =
      if j < count.val then ∑ m ∈ range w.val.length, rd (elL n) w.val m * rd (elL n) v.val (m * size.val + j) else rd (elL n) v.val j ⦄ := by
  have L := laws32 h
  have := v.property
  unfold lam.Lam.Insts.Seed_engineCheckWhole.mix lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1
  refine spec_bind (room_new L) fun room hr => spec_bind (lanes_default L) fun z hz => longs_ok (x := genL n) L 1#usize (fun sum ls _ => ?_) z hz
  refine eights_ok L 1#usize fun part lp => spec_bind (spread_weights h W w h8 _ rfl) fun ws hw => ?_
  refine spec_bind (ceil_ok count 8#usize (by simp)) fun runs er => ?_
  have er : runs.val = (count.val + 8 - 1) / 8 := er
  let F (j : ℕ) := ∑ m ∈ range w.val.length, rd (elL n) w.val m * rd (elL n) v.val (m * size.val + j)
  refine spec_bind (index_loop _ (fun k (s : Slice lam.Lam × lam.eight.Room U32 × alloc.vec.Vec (Long U32) × alloc.vec.Vec (Eight U32)) =>
    s.1.val.length = v.val.length ∧ Roomy s.2.1 ∧ s.2.2.1.val.length = 1 ∧ s.2.2.2.val.length = 1 ∧
      ∀ j, rd (elL n) s.1.val j = if j < 8 * k ∧ j < count.val then F j else rd (elL n) v.val j)
    (fun s => s.1.val.length = v.val.length ∧ ∀ j, rd (elL n) s.1.val j = if j < count.val then F j else rd (elL n) v.val j) _ _ _ (by simp)
    ⟨rfl, hr, ls, lp, by simp⟩ ?_ ?_) ?_
  · rintro run it it' ⟨t, room, s, p⟩ hrun e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i ei => ?_
    have ei : i.val = 8 * run.val := ei
    refine spec_bind (sub_ok count i (by omega)) fun i1 e1 => ?_
    refine spec_bind (Pₘ := fun r : Usize => r.val = min 8 (count.val - 8 * run.val)) ?_ fun here eh => ?_
    · split
      · refine spec_bind (Usize.mul_spec (by simp; omega)) fun i2 e2 => spec_mono (sub_ok count i2 (by simp at e2; omega)) fun r er => ?_
        simp at e2; scalar_tac
      · simp only [spec_ok]; scalar_tac
    refine spec_bind (vec_lend s 0#usize (by simp [g3])) ?_
    rintro ⟨a, back⟩ ⟨-, eb⟩
    refine spec_bind (lend_array a) ?_
    rintro ⟨s0, back0⟩ ⟨e0, eb0⟩
    refine spec_bind (lanes_default L) fun z hz => spec_bind (fill_spec s0 z (lanes_clone L z)) fun s1 e1 => ?_
    have l1 : s1.val.length = 512 := by rw [e1, List.length_replicate, e0, len_array]; rfl
    refine spec_bind (weigh_blocks h t size run here _ ws (ω := rd (elL n) w.val) (by simpa using hw.1) (by simpa using hw.2) room g2 _
      (by simp [eb, g3]) (fun l hl => ?_) p g4 (by omega) (by simp; omega)) ?_
    · rw [eb, rd_set, if_pos ⟨rfl, by simp [g3]⟩]
      exact ev_zero fun i => by rw [eb0 _ l1, e1]; exact rd_replicate _ (hz l) i
    rintro ⟨room1, s2, p1⟩ ⟨k1, k2, k3, k4⟩
    refine spec_bind (vec_at s2 0#usize (by simp [k2])) fun a2 h2 => spec_bind (reduce8 L (root_L n) a2) fun a3 h3 => ?_
    refine spec_bind (vec_lend p1 0#usize (by simp [k3])) ?_
    rintro ⟨_, back1⟩ ⟨-, eb1⟩
    refine spec_bind (scatter h t run here (back1 a3) (by simp [eb1, k3]) (by omega) (by omega)) fun t' ht => ?_
    refine (spec_ok _).2 ⟨_, rfl, ht.1.trans g1, k1, k2, by simp [eb1, k3], fun j => ?_⟩
    dsimp only
    rw [ht.2]
    split
    · next c =>
      rw [if_pos (by omega), eb1, rd_set, if_pos ⟨rfl, by simp [k3]⟩, h3 _ (by omega), ← h2.rd (ev _ _), show (0#usize).val = 0 from rfl, k4 _ (by omega)]
      refine sum_congr (by simp) fun m _ => ?_
      rw [g5, show m * size.val + 8 * run.val + (j - 8 * run.val) = m * size.val + j by omega, if_neg]
      rcases m with _ | m
      · omega
      · rw [Nat.succ_mul]; omega
    · next c => rw [g5]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨t, room, s, p⟩ e ⟨g1, -, -, -, g5⟩
    simp only [lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j => (g5 j).trans (if_congr (by omega) rfl rfl)⟩
  rintro ⟨t, s, p⟩ ht
  exact spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ => (spec_ok _).2 ht

end Refine.SeedEngineFirm.Slots
