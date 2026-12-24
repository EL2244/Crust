import Refine.SeedEngine.Proof.Ring.Grid
/-! # Weighted sums of planes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem wait_sum (z : R) {m full : ℕ} (hm : Degree m) (hf : full < 8) (hd : m ∣ full) (A B C ρ : ℕ → R) (w : R) :
    ∑ j ∈ range 8, z ^ (j % m) * (A j + if j < full + m then (if full ≤ j ∧ j < full + m then w else B j) *
      (if full ≤ j ∧ j < full + m then ρ (j - full) else C j) else 0) =
    ∑ j ∈ range 8, z ^ (j % m) * (A j + if j < full then B j * C j else 0) + w * sm z m ρ := by
  obtain ⟨k, rfl⟩ := hd
  rcases hm with rfl | rfl | rfl
  · have : k < 4 := by omega
    interval_cases k <;> simp [sum_range_succ, sm] <;> ring
  · have : k < 2 := by omega
    interval_cases k <;> simp [sum_range_succ, sm] <;> ring
  · have : k < 1 := by omega
    interval_cases k; simp [sum_range_succ, sm]; ring
theorem full_le {m full : ℕ} (hm : Degree m) (hf : full < 8) (hd : m ∣ full) : full + m ≤ 8 := by
  rcases hm with rfl | rfl | rfl <;> omega

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

omit w64' root in
theorem new_spec (z : R) (m : Usize) : check.ring.Sums.new I m ⦃ r => Shaped m.val r ∧ summed φ x z m.val r = 0 ⦄ := by
  unfold check.ring.Sums.new
  refine spec_bind (lanes_default L) fun l hl => spec_bind (copies_ok _ _ (eights_clone L _) 1#usize) fun long e1 => ?_
  refine spec_bind L.zero fun t ht => spec_bind (copies_ok _ _ (clone_array L.clone _) m) fun short e2 => ?_
  refine spec_bind (zero8 L) fun a ha => spec_bind (copies_ok _ _ (eights_clone L _) 2#usize) fun v e3 => (spec_ok _).2 ⟨?_, ?_⟩
  · simp [Shaped, e1, e2, e3]
  · simp only [summed, e1, e2]
    rw [sm_zero fun i _ => rd_replicate _ (ev_repeat ht) i, zero_add]
    refine sum_eq_zero fun j _ => ?_
    rw [rd_replicate _ (ev_repeat (hl j)), if_neg (by simp)]
    simp

omit w64' root in
theorem add_lanes_at (x : R) (short : Slice (Array W 512#usize)) (weight : Poly W) (rows : Slice (Poly W)) (c lanes : Usize) (h : lanes.val ≤ 256)
    (hc : c.val < short.val.length) (hr : c.val < rows.val.length) :
    check.ring.add_short_loop0_loop0 I ⟨0#usize, lanes⟩ short weight rows c ⦃ r => r.val.length = short.val.length ∧ ∀ d,
      rd (ev φ x) r.val d = rd (ev φ x) short.val d + if d = c.val then ev φ x weight * sm x lanes.val (fun a => rd (cell φ a) rows.val c.val) else 0 ⦄ := by
  unfold check.ring.add_short_loop0_loop0
  refine index_loop _ (fun k (r : Slice (Array W 512#usize)) => r.val.length = short.val.length ∧ ∀ d,
      rd (ev φ x) r.val d = rd (ev φ x) short.val d + if d = c.val then ev φ x weight * sm x k (fun a => rd (cell φ a) rows.val c.val) else 0)
    _ _ _ _ (by simp) ⟨rfl, by simp [sm]⟩ ?_ ?_
  · rintro a it it' r ha e ⟨g1, g2⟩
    simp only [check.ring.add_short_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_lend r c (by omega)) ?_
    rintro ⟨a1, back⟩ ⟨h1, hb⟩
    refine spec_bind (array_from_lend a1 a (by simp; omega)) ?_
    rintro ⟨s, back1⟩ ⟨es, hb1⟩
    refine spec_bind (slice_at rows c hr) fun a2 h2 => spec_bind (array_at a2 a (by simp; omega)) fun t ht => ?_
    have l1 : a1.val.length = 512 := len_array a1
    have lw : weight.val.length = 256 := len_array weight
    have ls : s.val.length = 512 - a.val := by simp [es]
    refine spec_bind (add_scaled_spec L s weight t (by omega)) fun s1 hs => (spec_ok _).2 ⟨_, rfl, by simp [hb, g1], fun d => ?_⟩
    have k : ev φ x (back1 s1) = ev φ x a1 + x ^ a.val * sm x 256 fun i => rd φ weight.val i * φ t := by
      rw [← sm_window (d := (512#usize).val) _ (by show _ ≤ 512; omega), ev, ev, ← sm_add]
      refine sm_congr fun j hj => ?_
      have hj : j < 512 := hj
      rw [hb1, rd_setSlice _ _ _ _ (by rw [hs.1, ls]; omega), hs.1, ls]
      by_cases c1 : a.val ≤ j
      · rw [if_pos (by omega), hs.2, es, rd_drop, Nat.add_sub_cancel' c1]
        split
        · rfl
        · rw [rd_past (l := weight.val) (by omega), zero_mul]
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [hb, rd_set]
    by_cases e : d = c.val
    · subst e
      have := g2 c.val
      rw [h1.rd, if_pos rfl] at this
      have t2 : rd (cell φ a.val) rows.val c.val = φ t := by rw [h2.rd]; exact ht.rd φ
      have t3 : (sm x 256 fun i => rd φ weight.val i * φ t) = φ t * ev φ x weight := by
        rw [ev, ← sm_mul]; exact sm_congr fun i _ => mul_comm _ _
      rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, k, this, t3, sm_succ, t2]
      ring
    · rw [if_neg fun k => e k.1, g2 d, if_neg e, if_neg e]
  · rintro it it' r e g
    simp only [check.ring.add_short_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

omit w64' root in
theorem add_short_spec (x : R) (short : Slice (Array W 512#usize)) (weight : Poly W) (rows : Slice (Poly W)) (lanes : Usize) (h : lanes.val ≤ 256)
    (hl : short.val.length = rows.val.length) : check.ring.add_short I short weight rows lanes ⦃ r => r.val.length = short.val.length ∧
      ∀ d < rows.val.length, rd (ev φ x) r.val d = rd (ev φ x) short.val d + ev φ x weight * sm x lanes.val (fun a => rd (cell φ a) rows.val d) ⦄ := by
  unfold check.ring.add_short check.ring.add_short_loop0
  refine index_loop _ (fun k (r : Slice (Array W 512#usize)) => r.val.length = short.val.length ∧ ∀ d,
      rd (ev φ x) r.val d = rd (ev φ x) short.val d + if d < k then ev φ x weight * sm x lanes.val (fun a => rd (cell φ a) rows.val d) else 0)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨g1, g2⟩
    simp only [check.ring.add_short_loop0.body, e, bind_tc_ok]
    rw [len_val] at hc
    refine spec_bind (add_lanes_at L x r weight rows c lanes h (by omega) hc) fun s hs => (spec_ok _).2 ⟨_, rfl, hs.1.trans g1, fun d => ?_⟩
    rw [hs.2, g2]
    rcases Nat.lt_trichotomy d c.val with k | rfl | k
    · rw [if_pos k, if_neg k.ne, if_pos (by omega), add_zero]
    · simp
    · rw [if_neg (by omega), if_neg k.ne', if_neg (by omega), add_zero]
  · rintro it it' r e ⟨g1, g2⟩
    simp only [check.ring.add_short_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun d hd => by rw [g2, if_pos (by simpa using hd)]⟩

omit L root in
theorem wait_spec (x : R) (waiting : Slice (Eight W)) (full : Usize) (weight : Poly W) (rows : Slice (Poly W)) (h2 : waiting.val.length = 2)
    (h : full.val + rows.val.length ≤ 8) : check.ring.wait I waiting full weight rows ⦃ r => r.val.length = 2 ∧ ∀ l < 8,
      rd (ev (cell φ l) x) r.val 0 = (if full.val ≤ l ∧ l < full.val + rows.val.length then ev φ x weight else rd (ev (cell φ l) x) waiting.val 0) ∧
      rd (ev (cell φ l) x) r.val 1 = if full.val ≤ l ∧ l < full.val + rows.val.length then rd (ev φ x) rows.val (l - full.val)
        else rd (ev (cell φ l) x) waiting.val 1 ⦄ := by
  unfold check.ring.wait check.ring.wait_loop
  refine index_loop _ (fun k (r : Slice (Eight W)) => r.val.length = 2 ∧ ∀ l < 8,
      rd (ev (cell φ l) x) r.val 0 = (if full.val ≤ l ∧ l < full.val + k then ev φ x weight else rd (ev (cell φ l) x) waiting.val 0) ∧
      rd (ev (cell φ l) x) r.val 1 = if full.val ≤ l ∧ l < full.val + k then rd (ev φ x) rows.val (l - full.val)
        else rd (ev (cell φ l) x) waiting.val 1) _ _ _ _ (by simp) ⟨h2, fun l _ => by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨g1, g2⟩
    simp only [check.ring.wait_loop.body, e, bind_tc_ok]
    rw [len_val] at hc
    refine spec_bind (slice_lend r 0#usize (by simp [g1])) ?_
    rintro ⟨a, back⟩ ⟨h1, hb⟩
    refine spec_bind (add_ok w64' full c (by omega)) fun i ei => spec_bind (put_ev (φ := φ) (x := x) a i weight) fun a1 p1 => ?_
    refine spec_bind (slice_lend (back a1) 1#usize (by simp [hb, g1])) ?_
    rintro ⟨a2, back1⟩ ⟨h3, hb1⟩
    refine spec_bind (add_ok w64' full c (by omega)) fun i1 e1 => spec_bind (slice_at rows c hc) fun a3 h4 => ?_
    refine spec_bind (put_ev (φ := φ) (x := x) a2 i1 a3) fun a4 p2 => (spec_ok _).2 ⟨_, rfl, by simp [hb1, hb, g1], fun l hl => ?_⟩
    have q0 : rd (ev (cell φ l) x) r.val 0 = ev (cell φ l) x a := h1.rd _
    have q1 : rd (ev (cell φ l) x) r.val 1 = ev (cell φ l) x a2 := by
      have := h3.rd (ev (cell φ l) x)
      rw [hb, rd_set, if_neg (by simp)] at this
      exact this
    have m1 : i.val % 8 = full.val + c.val := by omega
    have m2 : i1.val % 8 = full.val + c.val := by omega
    obtain ⟨k0, k1⟩ := g2 l hl
    have u0 : rd (ev (cell φ l) x) (back1 a4).val 0 = ev (cell φ l) x a1 := by
      rw [hb1, hb, rd_set, if_neg (by simp), rd_set, if_pos (by simp [g1])]
    have u1 : rd (ev (cell φ l) x) (back1 a4).val 1 = ev (cell φ l) x a4 := by rw [hb1, rd_set, if_pos (by simp [hb, g1])]
    rw [u0, u1, p1 l hl, p2 l hl, m1, m2, ← q0, ← q1, k0, k1]
    by_cases c1 : l = full.val + c.val
    · rw [if_pos c1, if_pos c1, if_pos (by omega), if_pos (by omega), c1, Nat.add_sub_cancel_left, h4.rd]
      exact ⟨rfl, rfl⟩
    · rw [if_neg c1, if_neg c1]
      have : (full.val ≤ l ∧ l < full.val + (c.val + 1)) ↔ (full.val ≤ l ∧ l < full.val + c.val) := by omega
      simp only [this, and_self]
  · rintro it it' r e g
    simp only [check.ring.wait_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

omit w64' root in
theorem flush_spec (z : R) {m : ℕ} (s : check.ring.Sums W) (l1 : s.long.val.length = 1) (l2 : s.short.val.length = m)
    (l3 : s.waiting.val.length = 2) (h8 : s.full.val ≤ 8) (hd : m ∣ s.full.val) (room : lam.eight.Room W) (hr : Roomy room) :
    check.ring.Sums.flush I s room ⦃ s' room' => Shaped m s' ∧ Roomy room' ∧ summed φ x z m s' = summed φ x z m s ⦄ := by
  unfold check.ring.Sums.flush
  split
  · next c =>
    refine spec_bind (vec_lend s.long 0#usize (by simp [l1])) ?_
    rintro ⟨a, back⟩ ⟨h0, hb⟩
    refine spec_bind (vec_at s.waiting 0#usize (by simp [l3])) fun a1 h1 => spec_bind (vec_at s.waiting 1#usize (by simp [l3])) fun a2 h2 => ?_
    refine spec_bind (room_add L x room hr a a1 a2) ?_
    rintro ⟨room1, a3⟩ ⟨r1, h3⟩
    refine (spec_ok _).2 ⟨by simp [Shaped, hb, l1, l2, l3], r1, ?_⟩
    simp only [summed, hb, c]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have q0 : rd (ev (cell φ j) x) s.long.val 0 = _ := h0.rd _
    have q1 : rd (ev (cell φ j) x) s.waiting.val 0 = _ := h1.rd _
    have q2 : rd (ev (cell φ j) x) s.waiting.val 1 = _ := h2.rd _
    rw [rd_set, if_pos (by simp [l1]), h3 j hj, if_neg (by simp), if_pos (by simpa using hj), q0, q1, q2, add_zero]
  · next c =>
    have : s.full.val ≠ 8 := fun k => c (by scalar_tac)
    exact (spec_ok _).2 ⟨⟨l1, l2, l3, by omega, hd⟩, hr, rfl⟩

omit root in
theorem add_spec (z : R) {m : ℕ} (hm : Degree m) (s : check.ring.Sums W) (hs : Shaped m s) (room : lam.eight.Room W) (hr : Roomy room)
    (weight : Poly W) (rows : Slice (Poly W)) (hl : rows.val.length = m) (lanes : Usize) (h : lanes.val ≤ 256)
    (past : ∀ a, lanes.val ≤ a → a < 256 → sm z m (rd (cell φ a) rows.val) = 0) :
    check.ring.Sums.add I s room weight rows lanes ⦃ s' room' => Shaped m s' ∧ Roomy room' ∧
      summed φ x z m s' = summed φ x z m s + ev φ x weight * sm z m (rd (ev φ x) rows.val) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hs
  have f8 := full_le hm l4 l5
  unfold check.ring.Sums.add
  split
  · refine spec_bind (lend_vec s.short) ?_
    rintro ⟨t, back⟩ ⟨et, hb⟩
    refine spec_bind (add_short_spec L x t weight rows lanes h (by rw [et, l2, hl])) fun t1 h1 => ?_
    refine (spec_ok _).2 ⟨⟨l1, by simp [hb, h1.1, et, l2], l3, l4, l5⟩, hr, ?_⟩
    simp only [summed, hb]
    rw [sm_congr (g := fun d => rd (ev φ x) s.short.val d + ev φ x weight * sm x lanes.val fun a => rd (cell φ a) rows.val d)
      fun d hd => by rw [h1.2 d (by omega), et], sm_add, sm_mul, sm_swap, ← sm_cut (d := 256) h past, ← sm_swap,
      sm_congr (f := fun c => sm x 256 fun i => rd (cell φ i) rows.val c) (g := rd (ev φ x) rows.val) fun d _ => (rd_ev rows.val d).symm]
    ring
  · refine spec_bind (lend_vec s.waiting) ?_
    rintro ⟨t, back⟩ ⟨et, hb⟩
    refine spec_bind (wait_spec (φ := φ) w64' x t s.full weight rows (by rw [et, l3]) (by omega)) fun t1 h1 => ?_
    refine spec_bind (add_ok w64' s.full _ (by rw [len_val]; omega)) fun i ei => ?_
    rw [len_val, hl] at ei
    refine spec_mono (flush_spec (x := x) L z { s with waiting := back t1, full := i } l1 l2 (by simp [hb, h1.1]) (by simp; omega)
      (by simp [ei, l5]) room hr) ?_
    rintro ⟨s', room'⟩ ⟨k1, k2, k3⟩
    refine ⟨k1, k2, k3.trans ?_⟩
    simp only [summed, hb, ei]
    rw [add_assoc, ← wait_sum z hm l4 l5]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have := h1.2 j (mem_range.1 hj)
    rw [this.1, this.2, hl, et]

omit w64' root in
theorem clear_spec (x : R) (t : Eight W) (full : Usize) (h : full.val ≤ 8) :
    check.ring.clear_from I t full ⦃ r => ∀ l < 8, ev (cell φ l) x r = if l < full.val then ev (cell φ l) x t else 0 ⦄ := by
  unfold check.ring.clear_from check.ring.clear_from_loop
  refine index_loop _ (fun k (r : Eight W) => full.val ≤ k ∧ ∀ l < 8, ev (cell φ l) x r = if full.val ≤ l ∧ l < k then 0 else ev (cell φ l) x t)
    _ _ _ _ (by simpa using h) ⟨le_rfl, fun l _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨g1, g2⟩
    have hj : j.val < 8 := hj
    simp only [check.ring.clear_from_loop.body, e, bind_tc_ok]
    refine spec_bind (zero_ev (x := x) L) fun a ha => spec_bind (put_ev (φ := φ) (x := x) r j a) fun r' hr' =>
      (spec_ok _).2 ⟨_, rfl, by omega, fun l hl => ?_⟩
    rw [hr' l hl, g2 l hl, ha, Nat.mod_eq_of_lt hj]
    split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨_, g⟩
    simp only [check.ring.clear_from_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
    rw [g l hl]
    have : (8#usize).val = 8 := rfl
    split_ifs <;> first | rfl | omega

theorem reduce_all_spec (short : Slice (Array W 512#usize)) (h : short.val.length ≤ 8) :
    check.ring.reduce_all I short ⦃ r => Pushed (ev φ x) (rd (ev φ x) short.val) short.val.length r.val ⦄ := by
  unfold check.ring.reduce_all check.ring.reduce_all_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => Pushed (ev φ x) (rd (ev φ x) short.val) k r.val) _ _ _ _ (by simp)
    (pushed_nil ..) ?_ ?_
  · rintro j it it' out hj e g
    simp only [check.ring.reduce_all_loop.body, e, bind_tc_ok]
    rw [len_val] at hj
    have := g.1
    refine spec_bind (slice_at short j hj) fun a h1 => spec_bind (reduce_spec L root a) fun a1 h2 => ?_
    refine spec_bind (push_ok w64' out a1 (by omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo]
    exact g.push (by rw [h2, h1.rd])
  · rintro it it' out e g
    simp only [check.ring.reduce_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

omit w64' root in
theorem add_lanes_spec (x z : R) {m : ℕ} (h0 : 0 < m) (parts : Slice (Poly W)) (hl : parts.val.length = m) (long : Eight W) :
    check.ring.add_lanes I parts long ⦃ r => r.val.length = m ∧
      sm z m (rd (ev φ x) r.val) = sm z m (rd (ev φ x) parts.val) + ∑ j ∈ range 8, z ^ (j % m) * ev (cell φ j) x long ⦄ := by
  unfold check.ring.add_lanes check.ring.add_lanes_loop
  have lm : (Slice.len parts).val = m := by rw [len_val, hl]
  refine index_loop _ (fun k (r : Slice (Poly W)) => r.val.length = m ∧
      sm z m (rd (ev φ x) r.val) = sm z m (rd (ev φ x) parts.val) + ∑ j ∈ range k, z ^ (j % m) * ev (cell φ j) x long) _ _ _ _
    (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨g1, g2⟩
    have hj : j.val < 8 := hj
    have := Nat.mod_lt j.val h0
    simp only [check.ring.add_lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (rem_ok j _ (by omega)) fun i ei => ?_
    rw [lm] at ei
    refine spec_bind (slice_at r i (by omega)) fun a h1 => spec_bind (take_ev (x := x) L long j) fun a1 h2 => ?_
    refine spec_bind (plus_ev (x := x) L a a1) fun a2 h3 => spec_bind (rem_ok j _ (by omega)) fun i1 e1 => ?_
    rw [lm] at e1
    refine spec_bind (slice_put r i1 a2 (by omega)) fun s es => (spec_ok _).2 ⟨_, rfl, by simp [es, g1], ?_⟩
    rw [es, sm_set _ z r.val a2 (by omega) (by omega), g2, sum_range_succ, e1, ← ei, h1.rd, h3, h2, Nat.mod_eq_of_lt hj]
    ring
  · rintro it it' r e g
    simp only [check.ring.add_lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem total_spec' {z : R} {m : ℕ} {e} (s : check.ring.Sums W) (hs : Shaped m s) (room : lam.eight.Room W) (hr : Roomy room)
    (powers : Slice (Poly W)) (hp : Powers φ x z m e powers.val) :
    check.ring.Sums.total I s room powers ⦃ r _ room' => Roomy room' ∧ ev φ x r = summed φ x z m s ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hs
  obtain ⟨m2, m8⟩ := degree_le hp.small.1
  unfold check.ring.Sums.total
  refine spec_bind (vec_lend s.waiting 0#usize (by simp [l3])) ?_
  rintro ⟨a, back⟩ ⟨h0, hb⟩
  refine spec_bind (clear_spec L x a s.full l4.le) fun a1 h1 => spec_bind (vec_lend s.long 0#usize (by simp [l1])) ?_
  rintro ⟨a2, back1⟩ ⟨h2, hb1⟩
  refine spec_bind (vec_at (back a1) 0#usize (by simp [hb, l3])) fun a3 h3 => spec_bind (vec_at (back a1) 1#usize (by simp [hb, l3])) fun a4 h4 => ?_
  refine spec_bind (room_add L x room hr a2 a3 a4) ?_
  rintro ⟨room1, a5⟩ ⟨r1, h5⟩
  refine spec_bind (reduce_all_spec w64' L root s.short.deref (by simp; omega)) fun parts hparts => ?_
  rw [deref_val, l2] at hparts
  refine spec_bind (vec_at (back1 a5) 0#usize (by simp [hb1, l1])) fun a6 h6 => spec_bind (reduce8 L root a6) fun long hlong => ?_
  refine spec_bind (lend_vec parts) ?_
  rintro ⟨t, back2⟩ ⟨et, hb2⟩
  refine spec_bind (add_lanes_spec L x z (m := m) (by omega) t (by rw [et, hparts.1]) long) fun t2 ht2 => ?_
  refine spec_bind (dot_spec L root powers _ (by simp [hb2, ht2.1, hp.length])) fun out ho => ?_
  refine spec_bind (wipe_polys L _) fun _ _ => spec_bind ((wipes_lanes L).array _) fun _ _ => (spec_ok _).2 ⟨r1, ?_⟩
  have k : ev φ x out = sm z m (rd (ev φ x) t2.val) := by
    rw [ho, hp.length, deref_val, hb2]
    exact sum_congr rfl fun j hj => by rw [hp.each j (mem_range.1 hj), mul_comm]
  rw [k, ht2.2, et, summed, sm_congr hparts.2]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have q6 := h6.rd (ev (cell φ j) x)
  have q3 := h3.rd (ev (cell φ j) x)
  have q4 := h4.rd (ev (cell φ j) x)
  rw [hb1, rd_set, if_pos (by simp [l1])] at q6
  rw [hb, rd_set, if_pos (by simp [l3])] at q3
  rw [hb, rd_set, if_neg (by simp)] at q4
  have q0 : rd (ev (cell φ j) x) s.waiting.val 0 = _ := h0.rd _
  have q2 : rd (ev (cell φ j) x) s.long.val 0 = _ := h2.rd _
  have q4 : rd (ev (cell φ j) x) s.waiting.val 1 = _ := q4
  rw [hlong j hj, ← q6, h5 j hj, ← q3, h1 j hj, q0, q2, q4]
  split <;> simp

theorem further_spec {z : R} {m : ℕ} {e} (sums : Slice (check.ring.Sums W)) (h0 : 0 < sums.val.length) (hl : sums.val.length < 2 ^ 40)
    (hs : ∀ s ∈ sums.val, Shaped m s) (room : lam.eight.Room W) (hr : Roomy room) (powers : Slice (Poly W)) (hp : Powers φ x z m e powers.val) :
    check.ring.further I sums room powers ⦃ r sums' room' => Roomy room' ∧ sums'.val.length = sums.val.length ∧ sums'.val[0]? = sums.val[0]? ∧
      r.val.length = sums.val.length - 1 ∧ ∀ i < sums.val.length - 1, rd (ev φ x) r.val i = rd (summed φ x z m) sums.val (i + 1) ⦄ := by
  unfold check.ring.further check.ring.further_loop
  refine spec_bind (sub_ok _ 1#usize (by simp; omega)) fun i _ => ?_
  refine index_loop _ (fun k (r : Slice (check.ring.Sums W) × lam.eight.Room W × alloc.vec.Vec (Poly W)) => 1 ≤ k ∧ Roomy r.2.1 ∧
    r.1.val.length = sums.val.length ∧ (∀ j, j = 0 ∨ k ≤ j → r.1.val[j]? = sums.val[j]?) ∧
    Pushed (ev φ x) (fun i => rd (summed φ x z m) sums.val (i + 1)) (k - 1) r.2.2.val) _ _ _ _ (by simp; omega)
    ⟨by simp, hr, rfl, fun _ _ => rfl, pushed_nil ..⟩ ?_ ?_
  · rintro j it it' ⟨t, room, out⟩ hj e ⟨g0, g1, g2, g3, g4⟩
    simp only [check.ring.further_loop.body, e, bind_tc_ok]
    rw [len_val] at hj
    dsimp only at g1 g2 g3 g4
    refine spec_bind (slice_lend t j (by omega)) ?_
    rintro ⟨a, back⟩ ⟨h1, hb⟩
    have h2 : At sums.val j.val a := (g3 j.val (.inr le_rfl)).symm.trans h1
    refine spec_bind (total_spec' w64' L root a (hs a h2.mem) room g1 powers hp) ?_
    rintro ⟨b, s2, room1⟩ ⟨r1, hb1⟩
    have := g4.1
    refine spec_bind (push_ok w64' out b (by omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, by omega, r1, by simp [hb, g2], fun k hk => ?_, ?_⟩
    · dsimp only
      rw [hb, List.getElem?_set_ne (by omega), g3 k (by omega)]
    · dsimp only
      rw [eo, show j.val + 1 - 1 = j.val - 1 + 1 by omega]
      exact g4.push (by rw [show j.val - 1 + 1 = j.val by omega, h2.rd, hb1])
  · rintro it it' ⟨t, room, out⟩ e ⟨g0, g1, g2, g3, g4⟩
    simp only [check.ring.further_loop.body, e, bind_tc_ok]
    rw [len_val] at g4
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3 0 (.inl rfl), g4⟩

end Refine.SeedEngine.Polys.Ring
