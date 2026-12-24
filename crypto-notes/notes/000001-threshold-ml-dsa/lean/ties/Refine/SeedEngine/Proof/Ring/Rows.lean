import Refine.SeedEngine.Proof.Ring.Sums
/-! # The rows of a line, group by group -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

omit w64' root in
theorem products_spec (z : R) {m count : ℕ} (h0 : 0 < m) (s : store.Store) (pairs : Slice (Wire × Wire)) (g : Usize) (hg : 256 * g.val ≤ count)
    (hp : ∀ p ∈ pairs.val, Wired s m count p.1.val ∧ Wired s m count p.2.val) (row u v : Slice (Poly W))
    (l1 : row.val.length = 2 * m - 1) (l2 : u.val.length = m) (l3 : v.val.length = m) :
    check.ring.products I s pairs g row u v ⦃ row' u' v' => row'.val.length = 2 * m - 1 ∧ u'.val.length = m ∧ v'.val.length = m ∧ ∀ a < 256,
      sm z (2 * m - 1) (rd (cell φ a) row'.val) =
        (pairs.val.map fun p => pt z m count (words s p.1.val) (256 * g.val + a) * pt z m count (words s p.2.val) (256 * g.val + a)).sum ⦄ := by
  unfold check.ring.products check.ring.products_loop
  refine spec_bind (zero_spec L) fun a ha => spec_bind (fill_spec row a (poly_clone L a)) fun row1 e1 => ?_
  refine index_loop _ (fun k (r : Slice (Poly W) × Slice (Poly W) × Slice (Poly W)) => r.1.val.length = 2 * m - 1 ∧ r.2.1.val.length = m ∧
    r.2.2.val.length = m ∧ ∀ a < 256, sm z (2 * m - 1) (rd (cell φ a) r.1.val) =
      ((pairs.val.take k).map fun p => pt z m count (words s p.1.val) (256 * g.val + a) * pt z m count (words s p.2.val) (256 * g.val + a)).sum)
    _ _ _ _ (by simp) ⟨by simp [e1, l1], l2, l3, fun b _ => ?_⟩ ?_ ?_
  · dsimp only
    rw [e1, sm_zero fun i _ => rd_replicate (φ := cell φ b) _ (ha b) i]; simp
  · rintro t it it' ⟨r, p, q⟩ ht e ⟨g1, g2, g3, g4⟩
    simp only [check.ring.products_loop.body, e, bind_tc_ok]
    rw [len_val] at ht
    dsimp only at g1 g2 g3 g4
    refine spec_bind (slice_at pairs t ht) ?_
    rintro ⟨w, w'⟩ hw
    have k := hp _ hw.mem
    refine fetch s w k.1.1 fun t1 et1 => spec_bind (planes_pt L z t1 g p h0 g2 (by rw [et1]; exact k.1.2) hg) fun p1 hp1 => ?_
    refine spec_bind (slice_at pairs t ht) ?_
    rintro ⟨w1, w1'⟩ hw1
    obtain ⟨rfl, rfl⟩ : w1 = w ∧ w1' = w' := by simpa using (Option.some.inj (hw1.symm.trans hw))
    refine fetch s w1' k.2.1 fun t2 et2 => spec_bind (planes_pt L z t2 g q h0 g3 (by rw [et2]; exact k.2.2) hg) fun q1 hq1 => ?_
    refine spec_bind (add_products_spec L z r p1 q1 (by omega)) fun r1 hr1 => (spec_ok _).2 ⟨_, rfl, hr1.1.trans g1, hp1.1, hq1.1, fun b hb => ?_⟩
    have := hr1.2 b
    rw [g1, hp1.1, hq1.1, hp1.2 b hb, hq1.2 b hb, g4 b hb, et1, et2] at this
    dsimp only
    rw [this, List.take_add_one, show pairs.val[t.val]? = some (w1, w1') from hw]
    simp
  · rintro it it' ⟨r, p, q⟩ e g
    simp only [check.ring.products_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

omit w64' root in
theorem add_planes_spec (z : R) {m count : ℕ} (h0 : 0 < m) (part : Slice U64) (hp : Either part.val (m * count)) (g : Usize)
    (hg : 256 * g.val ≤ count) (add : Bool) (row u : Slice (Poly W)) (l1 : m ≤ row.val.length) (l2 : u.val.length = m) :
    check.ring.add_planes I part g add row u ⦃ row' u' => row'.val.length = row.val.length ∧ u'.val.length = m ∧ ∀ a < 256,
      sm z m (rd (cell φ a) row'.val) = sm z m (rd (cell φ a) row.val) + (if add then 1 else -1) * pt z m count part.val (256 * g.val + a) ⦄ := by
  unfold check.ring.add_planes
  refine spec_bind (empty_ok part) fun b hb => ?_
  split
  · next c => exact (spec_ok _).2 ⟨rfl, l2, fun a _ => by rw [hb.1 c, pt_nil]; simp⟩
  next c =>
  refine spec_bind (planes_pt L z part g u h0 l2 (hp.resolve_left fun k => c (hb.2 k)) hg) fun u1 hu => ?_
  unfold check.ring.add_planes_loop
  have lu : (Slice.len u1).val = m := by rw [len_val, hu.1]
  refine spec_bind (index_loop _ (fun k (r : Slice (Poly W)) => r.val.length = row.val.length ∧ ∀ a,
    sm z m (rd (cell φ a) r.val) = sm z m (rd (cell φ a) row.val) + (if add then 1 else -1) * sm z k (rd (cell φ a) u1.val))
    (fun r => r.val.length = row.val.length ∧ ∀ a,
    sm z m (rd (cell φ a) r.val) = sm z m (rd (cell φ a) row.val) + (if add then 1 else -1) * sm z m (rd (cell φ a) u1.val)) _ _ _
    (by simp) ⟨rfl, by simp [sm]⟩ ?_ ?_) fun r hr => (spec_ok _).2 ⟨hr.1, hu.1, fun a ha => by rw [hr.2, hu.2 a ha]⟩
  · rintro c it it' r hc e ⟨g1, g2⟩
    simp only [check.ring.add_planes_loop.body, e, bind_tc_ok]
    rw [lu] at hc
    refine spec_bind (slice_at r c (by omega)) fun a h1 => spec_bind (slice_at u1 c (by omega)) fun a1 h2 => ?_
    refine spec_bind (Pₘ := fun a2 => ∀ i, rd φ a2.val i = rd φ a.val i + (if add then 1 else -1) * rd φ a1.val i) ?_ fun a2 h3 => ?_
    · unfold check.ring.signed
      split
      · exact spec_mono (plus_spec L a a1) fun _ h i => by rw [h, one_mul]
      · exact spec_mono (minus_spec L a a1) fun _ h i => by rw [h]; ring
    refine spec_bind (slice_put r c a2 (by omega)) fun t et => (spec_ok _).2 ⟨_, rfl, by simp [et, g1], fun i => ?_⟩
    rw [et, sm_set _ z r.val a2 hc (by omega), g2, sm_succ, h1.rd, h2.rd, cell, cell, cell, h3]
    ring
  · rintro it it' r e g
    simp only [check.ring.add_planes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lu ▸ g⟩

omit root in
theorem less_public_spec {count : ℕ} (hc : count < 2 ^ 40) (values : Slice U64) (hv : Either values.val count) (g : Usize) (hg : 256 * g.val ≤ count)
    (row : Poly W) : check.ring.less_public I values g row ⦃ r => ∀ a < 256, rd φ r.val a = rd φ row.val a - rd (w64 R) values.val (256 * g.val + a) ⦄ := by
  unfold check.ring.less_public
  refine spec_bind (empty_ok values) fun b hb => ?_
  split
  · next c => exact (spec_ok _).2 fun a _ => by rw [hb.1 c, rd_past (l := []) (by simp), sub_zero]
  next c =>
  have l := hv.resolve_left fun k => c (hb.2 k)
  refine spec_bind (mul_ok w64' 256#usize g (by simp; omega)) fun i ei => ?_
  have ei : i.val = 256 * g.val := by simpa using ei
  refine spec_bind (slice_from values i (by omega)) fun s es => spec_bind (read_spec L s) fun a ha => ?_
  exact spec_mono (minus_spec L row a) fun r h k hk => by rw [h, ha k hk, es, rd_drop, ei]

omit root in
theorem rows_loop_spec' {z : R} {m : ℕ} (e : small.Small) (he : IsSmall e m) (hz : modulusE m z = 0) (s : store.Store) (count stop : Usize)
    (hc : count.val < 2 ^ 40) (hstop : stop.val = upto count.val 256) (weights : Slice (Poly W)) (hw : stop.val ≤ weights.val.length)
    (sums : check.ring.Sums W) (hs : Shaped m sums) (room : lam.eight.Room W) (hr : Roomy room) (row u v : alloc.vec.Vec (Poly W))
    (l1 : row.val.length = 2 * m - 1) (l2 : u.val.length = m) (l3 : v.val.length = m) (linear star wire shown : Slice U64)
    (e1 : Either linear.val (m * count.val)) (e2 : Either star.val (m * count.val)) (e3 : Either wire.val (m * count.val))
    (e4 : Either shown.val count.val) (pairs : Slice (Wire × Wire))
    (hp : ∀ p ∈ pairs.val, Wired s m count.val p.1.val ∧ Wired s m count.val p.2.val) (ρ : ℕ → R)
    (hρ : ∀ i, ρ i = (pairs.val.map fun p => pt z m count.val (words s p.1.val) i * pt z m count.val (words s p.2.val) i).sum +
      pt z m count.val linear.val i + pt z m count.val star.val i - pt z m count.val wire.val i - rd (w64 R) shown.val i) :
    check.ring.rows_loop I ⟨0#usize, stop⟩ e.m e.low s count weights sums room row u v linear star wire pairs shown ⦃ r _ _ _ =>
      Shaped m r ∧ summed φ x z m r = summed φ x z m sums + ∑ i ∈ range count.val, rd (ev φ x) weights.val (i / 256) * x ^ (i % 256) * ρ i ⦄ := by
  obtain ⟨m2, m8⟩ := degree_le he.1
  have em := he.2.1
  have past : ∀ i, count.val ≤ i → ρ i = 0 := fun i hi => by
    have : rd (w64 R) shown.val i = 0 := rd_past (by rcases e4 with k | k <;> simp [k, hi])
    simp [hρ, pt_past z m _ hi, this]
  unfold upto at hstop
  unfold check.ring.rows_loop
  refine index_loop _ (fun k (r : check.ring.Sums W × lam.eight.Room W × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W)) =>
    Shaped m r.1 ∧ Roomy r.2.1 ∧ r.2.2.1.val.length = 2 * m - 1 ∧ r.2.2.2.1.val.length = m ∧ r.2.2.2.2.val.length = m ∧
      summed φ x z m r.1 = summed φ x z m sums + ∑ i ∈ range (256 * k), rd (ev φ x) weights.val (i / 256) * x ^ (i % 256) * ρ i)
    _ _ _ _ (by simp) ⟨hs, hr, l1, l2, l3, by simp⟩ ?_ ?_
  · rintro g it it' ⟨sm0, room, row, u, v⟩ hg ek ⟨g1, g2, g3, g4, g5, g6⟩
    simp only [check.ring.rows_loop.body, ek, bind_tc_ok]
    dsimp only at g1 g2 g3 g4 g5 g6
    have hg' : 256 * g.val ≤ count.val := by omega
    refine spec_bind (lend_vec row) ?_
    rintro ⟨t, b0⟩ ⟨et, hb0⟩
    refine spec_bind (lend_vec u) ?_
    rintro ⟨t1, b1⟩ ⟨et1, hb1⟩
    refine spec_bind (lend_vec v) ?_
    rintro ⟨t2, b2⟩ ⟨et2, hb2⟩
    refine spec_bind (products_spec L z (by omega) s pairs g hg' hp t t1 t2 (by rw [et, g3]) (by rw [et1, g4]) (by rw [et2, g5])) ?_
    rintro ⟨s3, s4, s5⟩ ⟨p1, p2, p3, p4⟩
    refine spec_bind (lend_vec (b0 s3)) ?_
    rintro ⟨s6, b3⟩ ⟨e6, hb3⟩
    rw [hb0] at e6
    refine spec_bind (lower_spec L hz e he s6 (by rw [e6, p1])) fun s7 h7 => spec_bind (lend_vec (b3 s7)) ?_
    rintro ⟨s8, b4⟩ ⟨e8, hb4⟩
    refine spec_bind (lend_vec (b1 s4)) ?_
    rintro ⟨s9, b5⟩ ⟨e9, hb5⟩
    rw [hb3] at e8; rw [hb1] at e9; rw [e6, p1] at h7
    refine spec_bind (add_planes_spec L z (by omega) linear e1 g hg' true s8 s9 (by rw [e8]; omega) (by rw [e9, p2])) ?_
    rintro ⟨s10, s11⟩ ⟨q1, q2, q3⟩
    refine spec_bind (lend_vec (b4 s10)) ?_
    rintro ⟨s12, b6⟩ ⟨e12, hb6⟩
    refine spec_bind (lend_vec (b5 s11)) ?_
    rintro ⟨s13, b7⟩ ⟨e13, hb7⟩
    rw [hb4] at e12; rw [hb5] at e13; rw [e8, h7.1] at q1
    refine spec_bind (add_planes_spec L z (by omega) star e2 g hg' true s12 s13 (by rw [e12]; omega) (by rw [e13, q2])) ?_
    rintro ⟨s14, s15⟩ ⟨r1, r2, r3⟩
    refine spec_bind (lend_vec (b6 s14)) ?_
    rintro ⟨s16, b8⟩ ⟨e16, hb8⟩
    refine spec_bind (lend_vec (b7 s15)) ?_
    rintro ⟨s17, b9⟩ ⟨e17, hb9⟩
    rw [hb6] at e16; rw [hb7] at e17; rw [e12, q1] at r1
    refine spec_bind (add_planes_spec L z (by omega) wire e3 g hg' false s16 s17 (by rw [e16]; omega) (by rw [e17, r2])) ?_
    rintro ⟨s18, s19⟩ ⟨u1, u2, u3⟩
    rw [e16, r1] at u1
    refine spec_bind (vec_lend (b8 s18) 0#usize (by simp [hb8]; omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hback⟩
    rw [hb8] at ha hback
    refine spec_bind (less_public_spec w64' L hc shown e4 g hg' a) fun a1 h1 => spec_bind (slice_at weights g (by omega)) fun a2 h2 => ?_
    have l6 : (back a1).val.length = 2 * m - 1 := by rw [hback, List.length_set, u1]
    refine spec_bind (vec_to (back a1) e.m (by omega)) fun s20 e20 => spec_bind (mul_ok w64' 256#usize g (by simp; omega)) fun i2 ei2 => ?_
    have ei2 : i2.val = 256 * g.val := by simpa using ei2
    refine spec_bind (sub_ok count i2 (by omega)) fun i3 ei3 => spec_bind (least_ok i3 256#usize) fun i4 ei4 => ?_
    have ei4 : i4.val = min i3.val 256 := ei4
    have val : ∀ b < 256, sm z m (rd (cell φ b) s20.val) = ρ (256 * g.val + b) := fun b hb => by
      have a0 : rd (cell φ b) s18.val 0 = rd φ a.val b := ha.rd _
      rw [e20, em, sm_take, hback, sm_set _ z s18.val a1 (by simp; omega) (by simp; omega), u3 b hb, e16, r3 b hb, e12, q3 b hb, e8, h7.2,
        p4 b hb, hρ]
      simp only [show (0#usize).val = 0 from rfl, a0, cell, h1 b hb, if_true, Bool.false_eq_true, if_false]
      ring
    refine spec_bind (add_spec (x := x) w64' L z he.1 sm0 g1 room g2 a2 s20 (by rw [e20, List.length_take]; omega) i4 (by omega)
      fun b k1 k2 => by rw [val b k2, past _ (by omega)]) ?_
    rintro ⟨sm1, room1⟩ ⟨v1, v2, v3⟩
    refine (spec_ok _).2 ⟨_, rfl, v1, v2, l6, by simp [hb9, u2], by simp [hb2, p3], ?_⟩
    dsimp only
    rw [v3, g6, Nat.mul_succ, sum_range_add, add_assoc, sm_congr (g := fun c => sm x 256 fun b => rd (cell φ b) s20.val c) fun d _ => rd_ev s20.val d,
      sm_swap, sm_congr val, ← h2.rd (ev φ x), sm, mul_sum]
    congr 2
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    rw [show (256 * g.val + b) / 256 = g.val by omega, show (256 * g.val + b) % 256 = b by omega]
    ring
  · rintro it it' ⟨sm0, room, row, u, v⟩ ek ⟨g1, _, _, _, _, g6⟩
    simp only [check.ring.rows_loop.body, ek, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, g6.trans ?_⟩
    congr 1
    refine (sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_).symm
    rw [past i (by simpa using hi), mul_zero]

theorem rows_loop_spec {z : R} {m : ℕ} (e : small.Small) (he : IsSmall e m) (hz : modulusE m z = 0) (s : store.Store) (count stop : Usize)
    (hc : count.val < 2 ^ 40) (hstop : stop.val = upto count.val 256) (weights : Slice (Poly W)) (hw : stop.val ≤ weights.val.length)
    (sums : check.ring.Sums W) (hs : Shaped m sums) (room : lam.eight.Room W) (hr : Roomy room) (row u v : alloc.vec.Vec (Poly W))
    (l1 : row.val.length = 2 * m - 1) (l2 : u.val.length = m) (l3 : v.val.length = m) (linear star wire shown : Slice U64)
    (e1 : Either linear.val (m * count.val)) (e2 : Either star.val (m * count.val)) (e3 : Either wire.val (m * count.val))
    (e4 : Either shown.val count.val) (pairs : Slice (Wire × Wire))
    (hp : ∀ p ∈ pairs.val, Wired s m count.val p.1.val ∧ Wired s m count.val p.2.val) :
    check.ring.rows_loop I ⟨0#usize, stop⟩ e.m e.low s count weights sums room row u v linear star wire pairs shown ⦃ r _ _ _ =>
      Shaped m r ∧ summed φ x z m r = summed φ x z m sums + ∑ i ∈ range count.val, rd (ev φ x) weights.val (i / 256) * x ^ (i % 256) *
        ((pairs.val.map fun p => pt z m count.val (words s p.1.val) i * pt z m count.val (words s p.2.val) i).sum + pt z m count.val linear.val i +
          pt z m count.val star.val i - pt z m count.val wire.val i - rd (w64 R) shown.val i) ⦄ :=
  rows_loop_spec' w64' L e he hz s count stop hc hstop weights hw sums hs room hr row u v l1 l2 l3 linear star wire shown e1 e2 e3 e4 pairs hp _
    fun _ => rfl

end Refine.SeedEngine.Polys.Ring
