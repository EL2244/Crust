-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Fixed
import Refine.FlatRegistered.Proof.Own.Twist
import Refine.Flat.Proof.Loops
/-! # Sums over lanes, steps and units -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Forms aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)

variable {B : Bool8 K L} {D : Drawn L} {n m : ℕ} {p q t w : ℕ → L} {f : ℕ → ℕ}

theorem dot_k_spec (x : Slice e.E) (k : Slice U64) (hx : Pt IsL x.val n p) (hk : Pt IsW k.val m f) (hm : m ≤ n) :
    boolean.forms.dot_k x k ⦃ r => toL r = ∑ i ∈ range m, p i * up (f i) ⦄ := by
  unfold boolean.forms.dot_k boolean.forms.dot_k_loop
  step as ⟨s, hs⟩
  refine WP.spec_bind (range_loop _ m (fun i y => accL y = ∑ j ∈ range i, p j * up (f j))
    (fun y => accL y = ∑ j ∈ range m, p j * up (f j)) _ _ (by simpa using hk.1) (by simp) (by simp [hs]) ?_ ?_) fun y hy => ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.dot_k_loop.body, h, bind_tc_ok]
    step with hx.at i (by omega) as ⟨u, hu⟩
    step with hk.at i hi as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hy, hu, hv.up, sum_range_succ]⟩
  · intro it y h hy
    simp only [boolean.forms.dot_k_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
  · step as ⟨r, hr⟩
    rw [hr, hy]
theorem zk_high_spec (hB : Words B) (hY : B.Y = twist) (x : Slice e.E) (hx : Pt IsL x.val 16 p) :
    boolean.forms.zk_high x ⦃ r => toL r = ∑ y ∈ range 16, p y * B.zk (16 + y) ⦄ := by
  refine WP.spec_mono (zk_high_of x (dot_k_spec x _ hx (by rw [to_slice_val]; exact ZK_HIGH_is) le_rfl)) fun r hr => ?_
  rw [hr, mul_sum]
  exact sum_congr rfl fun y hy => by rw [hB.high (mem_range.1 hy), hY]; ring

theorem turned_spec (x : Slice e.E) (c : e.E) (b : Usize) (hx : Pt IsL x.val 64 t) (hb : b.val ≤ 64) :
    boolean.plain.turned x c b ⦃ r => Pt IsL r.val 64 fun d => t d + toL c * (t d + t ((d + b.val) % 64)) ⦄ := by
  unfold boolean.plain.turned boolean.plain.turned_loop
  refine range_loop _ 64 (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val i fun d => t d + toL c * (t d + t ((d + b.val) % 64)))
    _ _ _ rfl (by simp) Pt.nil ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.plain.turned_loop.body, h, bind_tc_ok]
    step with hx.at i hi as ⟨u, hu⟩
    step with hx.at i hi as ⟨u', hu'⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step with hx.at k (by omega) as ⟨v, hv⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step as ⟨a3, h3⟩
    step with hy.pushed (by omega) (x := a3) (by rw [IsL, h3, h2, h1, hu, hu', hv, hk, hj]) as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it y h hy
    simp only [boolean.plain.turned_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩
theorem correlate_spec (x s : Slice e.E) (hx : Pt IsL x.val 6 p) (hs : Pt IsL s.val 64 D.lag) :
    boolean.plain.correlate x s ⦃ r => Pt IsL r.val 64 (Bool8.cr D p) ⦄ := by
  unfold boolean.plain.correlate boolean.plain.correlate_loop
  step with alloc.slice.Slice.to_vec_spec e.E.Insts.CoreCloneClone s (fun x _ => clone_eq x) as ⟨v, hv⟩
  refine range_loop _ 6 (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val 64 (Forms.turns p D.lag i)) _ _ _ (by simpa using hx.1)
    (by simp) ((hv ▸ hs : Pt IsL v.slice.val 64 D.lag).congr fun d hd => by simp [Forms.turns, eqv, Nat.mod_eq_of_lt hd]) ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.plain.correlate_loop.body, h, bind_tc_ok]
    step with hx.at i hi as ⟨u, hu⟩
    step with one_shl i (by omega) as ⟨b, hb⟩
    have : 2 ^ i.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hi.le
    step with turned_spec _ u b hy.deref (by omega) as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'.congr fun d _ => by rw [turns_step, hu, hb]⟩
  · intro it y h hy
    simp only [boolean.plain.correlate_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

theorem lane_weights_spec (hB : Words B) (al zy : Slice e.E) (ha : Pt IsL al.val 6 D.al) (hz : Pt IsL zy.val 32 (eqv 5 D.zy)) :
    boolean.forms.lane_weights al zy ⦃ r => Pt IsL r.val 25 (B.wb1 D) ⦄ := by
  unfold boolean.forms.lane_weights boolean.forms.lane_weights_loop
  step with ha.at 1#usize (by simp) as ⟨a1, h1⟩
  step with ha.at 3#usize (by simp) as ⟨a2, h2⟩
  step as ⟨a3, h3⟩
  step with ha.at 2#usize (by simp) as ⟨a4, h4⟩
  step with ha.at 3#usize (by simp) as ⟨a5, h5⟩
  step as ⟨a6, h6⟩
  step with ha.at 0#usize (by simp) as ⟨a7, h7⟩
  step with ha.at 2#usize (by simp) as ⟨a8, h8⟩
  step as ⟨a9, h9⟩
  step with ha.at 1#usize (by simp) as ⟨a10, h10⟩
  step with ha.at 0#usize (by simp) as ⟨a11, h11⟩
  have hq : Pt IsL (Array.make 5#usize [a3, a6, a9, a10, a11]).val 5
      ([D.al 1 + D.al 3, D.al 2 + D.al 3, D.al 0 + D.al 2, D.al 1, D.al 0].getD · 0) := by
    refine ⟨rfl, fun i hi => ?_⟩
    interval_cases i
    exacts [h3.trans (by rw [h1, h2]; rfl), h6.trans (by rw [h4, h5]; rfl), h9.trans (by rw [h7, h8]; rfl), h10, h11]
  refine range_loop _ 25 (fun i (y : alloc.vec.Vec e.E) => Pt IsL y.val i (B.wb1 D)) _ _ _ rfl (by simp) Pt.nil ?_ ?_
  · intro i it it' y hi h hy
    simp only [boolean.forms.lane_weights_loop.body, h, bind_tc_ok]
    step as ⟨j, hj⟩
    step with hz.at j (by omega) as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step with hq.array_at k (by omega) as ⟨v, hv⟩
    step as ⟨k', hk'⟩
    step with DELTA_is.array_at k' (by omega) as ⟨c, hc⟩
    step as ⟨b1, e1⟩
    step as ⟨b2, e2⟩
    step with hy.pushed (by omega) (x := b2) (by
      rw [IsL, e2, e1, hu, hv, hc.up, hj, hk, hk', Bool8.wb1, hB.d (Nat.mod_lt _ (by norm_num)), mul_assoc]) as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it y h hy
    simp only [boolean.forms.lane_weights_loop.body, h, bind_tc_ok]
    exact ⟨y, rfl, hy⟩

theorem columns_spec (x : Slice e.E) (hx : Pt IsL x.val 32 w) :
    boolean.forms.columns x ⦃ r => Pt IsL r.val 5 fun c => ∑ y ∈ range 5, w (c + 5 * y) ⦄ := by
  unfold boolean.forms.columns boolean.forms.columns_loop
  refine WP.spec_mono (fill_packed id _ (fun c v => toL v = ∑ y ∈ range 5, w (c + 5 * y)) 5#usize _ le_rfl ?_ ?_)
    fun r hr => ⟨by simp, hr⟩
  · intro i it it' y hi h
    have hi : i.val < 5 := hi
    simp only [boolean.forms.columns_loop.body, h, bind_tc_ok, id]
    step with hx.at i (by omega) as ⟨u0, e0⟩
    step as ⟨j1, f1⟩
    step with hx.at j1 (by omega) as ⟨u1, e1⟩
    step as ⟨s1, g1⟩
    step as ⟨j2, f2⟩
    step with hx.at j2 (by omega) as ⟨u2, e2⟩
    step as ⟨s2, g2⟩
    step as ⟨j3, f3⟩
    step with hx.at j3 (by omega) as ⟨u3, e3⟩
    step as ⟨s3, g3⟩
    step as ⟨j4, f4⟩
    step with hx.at j4 (by omega) as ⟨u4, e4⟩
    step as ⟨s4, g4⟩
    step as ⟨y', hy'⟩
    refine ⟨s4, ?_, by rw [hy']⟩
    rw [g4, g3, g2, g1, e0, e1, e2, e3, e4, f1, f2, f3, f4]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.mul_zero, Nat.add_zero]
  · intro it it' y h
    simp only [boolean.forms.columns_loop.body, h, bind_tc_ok, id]
    exact (WP.spec_ok _).2 rfl

theorem by_side_spec (hB : Words B) (wb1 r x : Slice e.E) (h1 : Pt IsL wb1.val 25 (B.wb1 D)) (hr : Pt IsL r.val 64 (Bool8.cr D p))
    (hx : Pt IsL x.val 32 w) : boolean.forms.by_side wb1 r x ⦃ s0 s1 =>
      toL s0 = Bool8.pulled D B.wb0 p w ∧ toL s1 = Bool8.pulled D (B.wb1 D) p w ⦄ := by
  have rot : ∀ i < 25, rotOf i < 63 := by decide
  let u (i : ℕ) := Bool8.cr D p (rotOf i) * (w i + ∑ y ∈ range 5, w ((i % 5 + 4) % 5 + 5 * y)) +
    Bool8.cr D p (rotOf i + 1) * ∑ y ∈ range 5, w ((i % 5 + 1) % 5 + 5 * y)
  unfold boolean.forms.by_side boolean.forms.by_side_loop
  step with columns_spec x hx as ⟨col, hc⟩
  step as ⟨s0, e0⟩
  step as ⟨s1, e1⟩
  refine WP.spec_bind (range_loop _ 25 (fun i (y : e.PlainAcc × e.PlainAcc) =>
    accL y.1 = ∑ j ∈ range i, u j * B.wb0 (dst j) ∧ accL y.2 = ∑ j ∈ range i, u j * B.wb1 D (dst j))
    (fun y => accL y.1 = ∑ j ∈ range 25, u j * B.wb0 (dst j) ∧ accL y.2 = ∑ j ∈ range 25, u j * B.wb1 D (dst j)) _ _ rfl
    (by simp) (by simp [e0, e1]) ?_ ?_) ?_
  · rintro i it it' ⟨y0, y1⟩ hi h ⟨g0, g1⟩
    simp only [boolean.forms.by_side_loop.body, h, bind_tc_ok]
    step with RHO_is.array_at i hi as ⟨turn, ht⟩
    have := rot _ hi
    step as ⟨c, hc'⟩
    step with lane_after_pi_spec i hi as ⟨d, hto, lt⟩
    step with hr.at turn (by omega) as ⟨a1, f1⟩
    step with hx.at i (by omega) as ⟨a2, f2⟩
    step as ⟨j1, k1⟩
    step as ⟨j2, k2⟩
    step with hc.array_at j2 (by omega) as ⟨a3, f3⟩
    step as ⟨a4, f4⟩
    step as ⟨a5, f5⟩
    step as ⟨j3, k3⟩
    step with hr.at j3 (by omega) as ⟨a6, f6⟩
    step as ⟨j4, k4⟩
    step as ⟨j5, k5⟩
    step with hc.array_at j5 (by omega) as ⟨a7, f7⟩
    step as ⟨a8, f8⟩
    step as ⟨v, hv⟩
    have hu : toL v = u i.val := by rw [hv, f8, f7, f6, f5, f4, f3, f2, f1, k5, k4, k3, k2, k1, hc', ht]
    step with WB0_is.array_at d lt as ⟨b, hb⟩
    step as ⟨z0, l0⟩
    step with h1.at d lt as ⟨b', hb'⟩
    step as ⟨z1, l1⟩
    exact ⟨(z0, z1), rfl, by rw [l0, g0, hu, hb.up, ← hB.wb0 lt, hto, sum_range_succ],
      by rw [l1, g1, hu, hb', hto, sum_range_succ]⟩
  · rintro it ⟨y0, y1⟩ h hy
    simp only [boolean.forms.by_side_loop.body, h, bind_tc_ok]
    exact ⟨(y0, y1), rfl, hy⟩
  · rintro ⟨y0, y1⟩ ⟨g0, g1⟩
    step as ⟨r0, f0⟩
    step as ⟨r1, f1⟩
    exact ⟨f0.trans g0, f1.trans g1⟩

theorem shifted_spec (x y : Slice e.E) (hx : Pt IsL x.val 256 p) (hy : Pt IsL y.val 256 q) : boolean.forms.shifted x y ⦃ r =>
    toL r = ∑ u ∈ range 10, ∑ j ∈ Ico 1 24, p (24 * u + j) * q (24 * u + j - 1) ⦄ := by
  have := ROUNDS_val
  unfold boolean.forms.shifted boolean.forms.shifted_loop
  refine range_loop _ 10 (fun i s => toL s = ∑ u ∈ range i, ∑ j ∈ Ico 1 24, p (24 * u + j) * q (24 * u + j - 1)) _ _ _
    UNITS_val (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' s hi h hs
    simp only [boolean.forms.shifted_loop.body, h, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [this] at ha
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step with hx.between a1 a2 (by omega) (by omega) as ⟨c1, e1⟩
    step as ⟨a3, h3⟩
    step as ⟨a4, h4⟩
    step with hy.between a a4 (by omega) (by omega) as ⟨c2, e2⟩
    step with dot_spec c1 c2 e1 e2 as ⟨v, hv⟩
    step with plus_spec as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, hs, hv, sum_range_succ, sum_Ico_eq_sum_range, show min (a2.val - a1.val) (a4.val - a.val) = 24 - 1 by omega]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [show a1.val + j = 24 * i.val + (1 + j) by omega, show a.val + j = 24 * i.val + (1 + j) - 1 by omega]
  · intro it s h hs
    simp only [boolean.forms.shifted_loop.body, h, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
theorem over_units_spec (x : Slice e.E) (j : Usize) (hx : Pt IsL x.val 256 p) (hj : j.val < 24) :
    boolean.forms.over_units x j ⦃ r => toL r = ∑ u ∈ range 10, p (24 * u + j.val) ⦄ := by
  have := ROUNDS_val
  unfold boolean.forms.over_units boolean.forms.over_units_loop
  refine range_loop _ 10 (fun i s => toL s = ∑ u ∈ range i, p (24 * u + j.val)) _ _ _ UNITS_val (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' s hi h hs
    simp only [boolean.forms.over_units_loop.body, h, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [this] at ha
    step as ⟨a1, h1⟩
    step with hx.at a1 (by omega) as ⟨v, hv⟩
    step with plus_spec as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hs, hv, h1, ha, sum_range_succ]⟩
  · intro it s h hs
    simp only [boolean.forms.over_units_loop.body, h, bind_tc_ok]
    exact ⟨s, rfl, hs⟩
theorem first_steps_spec (x y0 y1 : Slice e.E) (hx : Pt IsL x.val 8 p) (h0 : Pt IsL y0.val 256 q) (h1 : Pt IsL y1.val 256 t) :
    boolean.forms.first_steps x y0 y1 ⦃ a b =>
      toL a = ∑ u ∈ range 10, eqv 8 p u * q (24 * u) ∧ toL b = ∑ u ∈ range 10, eqv 8 p u * t (24 * u) ⦄ := by
  have := ROUNDS_val
  unfold boolean.forms.first_steps boolean.forms.first_steps_loop
  refine range_loop _ 10 (fun i (s : e.E × e.E) => toL s.1 = ∑ u ∈ range i, eqv 8 p u * q (24 * u) ∧
    toL s.2 = ∑ u ∈ range i, eqv 8 p u * t (24 * u)) _ _ _ UNITS_val (by simp) (by simp [toL_ZERO]) ?_ ?_
  · rintro i it it' ⟨s0, s1⟩ hi h ⟨g0, g1⟩
    simp only [boolean.forms.first_steps_loop.body, h, bind_tc_ok]
    step with eq_at_spec x i hx (by norm_num) as ⟨c, hc⟩
    step as ⟨a, ha⟩
    rw [this] at ha
    step with h0.at a (by omega) as ⟨v, hv⟩
    step as ⟨v', hv'⟩
    step with plus_spec as ⟨z0, e0⟩
    step as ⟨b, hb⟩
    rw [this] at hb
    step with h1.at b (by omega) as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    step with plus_spec as ⟨z1, e1⟩
    exact ⟨(z0, z1), rfl, by rw [e0, g0, hv', hc, hv, ha, sum_range_succ], by rw [e1, g1, hu', hc, hu, hb, sum_range_succ]⟩
  · rintro it ⟨s0, s1⟩ h hs
    simp only [boolean.forms.first_steps_loop.body, h, bind_tc_ok]
    exact ⟨(s0, s1), rfl, hs⟩

end Refine.FlatRegistered.Code
