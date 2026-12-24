import Refine.SeedEngineFirm.Proof.Prove.Star.Base
import Refine.SeedEngineFirm.Proof.Prove.Star.Math
import Refine.SeedEngine.Proof.Check.Base
/-! # The weights of a bundle, and sums of turned lanes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {m : ℕ}

/-- The laws of whole elements modulo 2^17. -/
abbrev Law : Prop := Check.Proof.WholeLaws (overTwo 17).toChecks (fun _ => True) (elL 17) lam.Lam.Insts.Seed_engineCheckWhole
/-- Words of 32 bits as an element. -/
abbrev short : Ring.Poly U32 → Lam 17 := ev (num (Lam 17) (·.val)) (genL 17)
theorem laws32 : Polys.Laws U32.Insts.Seed_engineLamWord (num (Lam 17) (·.val)) := plain32.onL (by omega)

theorem bits_eq : check.prove.BITS = 32#usize := by unfold check.prove.BITS; rfl
theorem down_el (a : lam.Lam) : down (show 17 ≤ 32 by omega) (elL 32 a) = elL 17 a := by rw [elL, along_map, down_gen, elL]
theorem times17 (a b : lam.Lam) : lam.Lam.times a b check.prove.BITS ⦃ r => elL 17 r = elL 17 a * elL 17 b ⦄ :=
  bits_eq ▸ spec_mono (lam_times a b 32#usize (by simp)) fun r h => by
    rw [← down_el r, show elL 32 r = elL 32 a * elL 32 b from h.2, map_mul, down_el, down_el]
theorem plus17 (a b : lam.Lam) : lam.Lam.plus a b check.prove.BITS ⦃ r => elL 17 r = elL 17 a + elL 17 b ⦄ :=
  bits_eq ▸ spec_mono (lam_plus a b 32#usize (by simp)) fun r h => by
    rw [← down_el r, show elL 32 r = elL 32 a + elL 32 b from h.2, map_add, down_el, down_el]
theorem minus17 (a b : lam.Lam) : lam.Lam.minus a b check.prove.BITS ⦃ r => elL 17 r = elL 17 a - elL 17 b ⦄ :=
  bits_eq ▸ spec_mono (lam_minus a b 32#usize (by simp)) fun r h => by
    rw [← down_el r, show elL 32 r = elL 32 a - elL 32 b from h.2, map_sub, down_el, down_el]
theorem of17 (a : Ring.Poly U32) : lam.Lam.of U32.Insts.Seed_engineLamWord a check.prove.BITS ⦃ r => elL 17 r = short a ⦄ :=
  bits_eq ▸ spec_mono (lam_of_spec plain32 a 32#usize (by simp)) fun r h => by
    rw [← down_el r, show elL 32 r = inL 32 (·.val) a from h.2]
    exact (ev_map _ a).trans (by rw [num_map, down_gen])
theorem vec_el {v : alloc.vec.Vec lam.Lam} {l} (h : v.val.map (elL 17) = l) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) v i ⦃ a => elL 17 a = l.getD i.val 0 ⦄ :=
  spec_mono (vec_at v i (by simpa [← h] using hi)) fun a ha => by rw [← h, rd_getD, ha.rd]

theorem narrow_spec (W : Words64) (v : Slice lam.Lam) (h : v.val.length < 2 ^ 60) :
    check.prove.narrow v ⦃ r => r.val.map short = v.val.map (elL 17) ⦄ := by
  unfold check.prove.narrow check.prove.narrow_loop
  refine rel_loop (List.forall₂_refl (Rₐ := Eq) v.val) _ (fun pre (r : alloc.vec.Vec (Ring.Poly U32)) => r.val.map short = pre.map (elL 17))
    _ _ (by simp) _ (by simp) ?_ ?_
  · rintro i it it' x c _ pre rest e hi hx rfl nx hp
    have := At.lt hx
    have := congrArg List.length hp
    simp only [check.prove.narrow_loop.body, nx, bind_tc_ok]
    refine spec_bind (slice_at v i (At.lt hx)) fun a ha => ?_
    obtain rfl := At.eq ha hx
    simp only [lift, bind_tc_ok]
    refine spec_bind (read_spec laws32 _) fun u hu => spec_bind (push_ok W x u (by simp at this; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, List.map_append, List.map_append, hp, List.map_singleton, List.map_singleton, elL_ev, short, ev_read hu]
  · intro it it' x nx hp
    simp only [check.prove.narrow_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩

theorem times_all_spec (W : Words64) (v : Slice lam.Lam) (w : lam.Lam) (h : v.val.length < 2 ^ 60) :
    check.prove.times_all v w ⦃ r => r.val.map (elL 17) = (v.val.map (elL 17)).map (· * elL 17 w) ⦄ := by
  unfold check.prove.times_all check.prove.times_all_loop
  refine rel_loop (List.forall₂_refl (Rₐ := Eq) v.val) _ (fun pre (r : alloc.vec.Vec lam.Lam) =>
    r.val.map (elL 17) = (pre.map (elL 17)).map (· * elL 17 w)) _ _ (by simp) _ (by simp) ?_ ?_
  · rintro i it it' x c _ pre rest e hi hx rfl nx hp
    have := At.lt hx
    have := congrArg List.length hp
    simp only [check.prove.times_all_loop.body, nx, bind_tc_ok]
    refine spec_bind (slice_at v i (At.lt hx)) fun a ha => ?_
    obtain rfl := At.eq ha hx
    refine spec_bind (times17 _ _) fun u hu => spec_bind (push_ok W x u (by simp at this; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [hr, List.map_append, hp, List.map_singleton, hu]
  · intro it it' x nx hp
    simp only [check.prove.times_all_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩

theorem powers_of_spec (W : Words64) (I : Law) (ζ : lam.Lam) :
    check.prove.powers_of ζ ⦃ r => r.val.map (elL 17) = (List.range 257).map (elL 17 ζ ^ ·) ⦄ := by
  unfold check.prove.powers_of check.prove.powers_of_loop
  refine spec_bind (I.node 1#usize (by simp)) fun one h1 => spec_bind (copies_ok _ one rfl _) fun v hv => ?_
  have h1 : elL 17 one = 1 := h1.2.trans I.nodes.2
  refine index_loop _ (fun k (r : alloc.vec.Vec lam.Lam) => r.val.length = 257 ∧ ∀ j ≤ k, rd (elL 17) r.val j = elL 17 ζ ^ j) _ _ _ _ (by simp)
    ⟨by rw [hv, List.length_replicate]; rfl, fun j hj => by rw [hv, rd_replicate', if_pos (by simp at hj ⊢; omega), h1, show j = 0 by simpa using hj, pow_zero]⟩ ?_ ?_
  · rintro i it it' x hi nx ⟨l, hx⟩
    have hi : i.val < 256 := by simpa using hi
    simp only [check.prove.powers_of_loop.body, nx, bind_tc_ok]
    refine spec_bind (vec_at x i (by omega)) fun a ha => spec_bind (times17 _ _) fun u hu => spec_bind (add_ok W _ _ (by simp; omega)) fun j hj => ?_
    have hj : j.val = i.val + 1 := by simpa using hj
    refine spec_bind (vec_lend x j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_set, l], fun k hk => ?_⟩
    rw [hback, rd_set]
    split
    · next c => rw [hu, ← ha.rd (elL 17), hx _ le_rfl, c.1, hj, pow_succ (elL 17 ζ)]
    · next c => exact hx k (by omega)
  · rintro it it' x nx ⟨l, hx⟩
    simp only [check.prove.powers_of_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Check.Proof.ext_getD (by simp [l]) fun k hk => ?_⟩
    have hk : k < 257 := by simpa [l] using hk
    rw [rd_getD, hx k (by simp; omega), Check.Proof.getD_range_map, if_pos hk]

/-- The code holds the powers of z, the weights w and the powers of the first weight. -/
structure Weighted (m : ℕ) (w : List (Lam 17)) (b : check.prove.Weights) : Prop where
  z : b.z.val.map (elL 17) = (List.range m).map (zetaL m 17 ^ ·)
  drawn : b.w.val.map (elL 17) = w
  powers : b.powers.val.map (elL 17) = (List.range 257).map (w.getD 0 0 ^ ·)

theorem step_spec (W : Words64) {y : Star} {w b} (h : Weighted y.m w b) (hw : w.length = 1 + upto y.lin.length 256) (count a i : Usize)
    (hc : count.val = y.lin.length) (h0 : 0 < y.lin.length) (ha : a.val + 256 ≤ y.m * y.lin.length) (hb : y.m * y.lin.length < 2 ^ 60) (hi : i.val < 256) :
    check.prove.Weights.step b count a i ⦃ r => elL 17 r = less (w.getD 0 0) (fun i => y.lane w (a.val + i)) i.val ⦄ := by
  unfold check.prove.Weights.step check.prove.Weights.step_loop
  refine spec_bind (put_loop (elL 17) (·.val) _ 0 (fun n => w.getD 0 0 ^ n * y.lane w (a.val + (i.val + 255 * n) % 256)) _ _ _ (by simp)
    (by simp) ?_ ?_) fun ends he => ?_
  · intro n it it' t _ hn nx _ _
    have hn : n.val < 2 := by simpa using hn
    simp only [check.prove.Weights.step_loop.body, nx, bind_tc_ok]
    refine spec_bind (mul_ok W _ _ (by simp; omega)) fun i1 e1 => spec_bind (add_ok W _ _ (by simp at e1; omega)) fun i2 e2 => ?_
    refine spec_bind (rem_ok _ _ (by simp)) fun i3 e3 => spec_bind (add_ok W _ _ (by simp at e3; omega)) fun lane el => ?_
    have el : lane.val = a.val + (i.val + 255 * n.val) % 256 := by simp at e1 e3; rw [el, e3, e2, e1]
    have q := Nat.mod_lt lane.val h0
    refine spec_bind (rem_ok _ _ (by omega)) fun i4 e4 => spec_bind (div_ok _ _ (by simp)) fun i5 e5 => ?_
    rw [hc] at e4
    have m1 : y.lin.length ≤ y.m * y.lin.length := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun z => by simp [z] at ha)
    refine spec_bind (add_ok W _ _ (by simp at e5 ⊢; omega)) fun i6 e6 => ?_
    have e6 : i6.val = 1 + lane.val % y.lin.length / 256 := by simp at e5 e6; rw [e6, e5, e4]
    refine spec_bind (vec_el h.drawn i6 (by rw [hw, upto]; omega)) fun l hl => spec_bind (rem_ok _ _ (by omega)) fun i7 e7 => ?_
    refine spec_bind (rem_ok _ _ (by simp)) fun i8 e8 => spec_bind (add_ok W _ _ (by simp at e8; omega)) fun i9 e9 => ?_
    have e9 : i9.val = lane.val % y.lin.length % 256 + n.val := by simp at e8; rw [e9, e8, e7, hc]
    refine spec_bind (vec_el h.powers i9 (by simp; omega)) fun l1 hl1 => spec_bind (times17 _ _) fun u hu => spec_bind (div_ok _ _ (by omega)) fun d ed => ?_
    have hd : d.val < y.m := by rw [ed, hc, Nat.div_lt_iff_lt_mul h0]; omega
    refine spec_bind (vec_el h.z d (by simpa using hd)) fun l2 hl2 => spec_bind (times17 _ _) fun v hv => ?_
    refine spec_bind (array_put t n v (by simpa using hn)) fun r hr => (spec_ok _).2 ⟨_, v, rfl, by simpa using hr, ?_⟩
    rw [hv, hu, hl, hl1, hl2, Check.Proof.getD_range_map, Check.Proof.getD_range_map, if_pos hd, if_pos (by omega), ← el, Star.lane, Star.point, e6, e9, ed, hc]
    ring
  · intro it it' t nx
    simp only [check.prove.Weights.step_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have a0 := he.2 0
  have a1 := he.2 1
  rw [if_pos (by simp)] at a0 a1
  split
  · next c =>
    refine spec_bind (array_at ends _ (by simp)) fun u hu => spec_bind (array_at ends _ (by simp)) fun v hv => spec_mono (plus17 _ _) fun r hr => ?_
    have c : i.val = 0 := by simp [c]
    rw [hr, ← hu.rd (elL 17), ← hv.rd (elL 17), less, if_pos c]
    simp only [c] at a0 a1
    exact congrArg₂ _ (a0.trans (by simp)) (a1.trans (by simp))
  · next c =>
    refine spec_bind (array_at ends _ (by simp)) fun u hu => spec_bind (array_at ends _ (by simp)) fun v hv => spec_mono (minus17 _ _) fun r hr => ?_
    have c : i.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
    rw [hr, ← hu.rd (elL 17), ← hv.rd (elL 17), less, if_neg c]
    refine congrArg₂ _ (a0.trans ?_) (a1.trans ?_)
    · simp [Nat.mod_eq_of_lt hi]
    · rw [show (i.val + 255 * (1 - 0)) % 256 = i.val - 1 by omega]; simp

theorem weighted_spec (h0 : 0 < m) {s : Lam 17} {x} (t : Ring.Poly U32) (b : Slice (Ring.Poly U32)) (planes : Slice U64) (lane : Usize) (minus : Bool)
    (hb : b.val.map short = ((List.range m).map (zetaL m 17 ^ ·)).map (· * s)) (hp : Points m planes.val x) (hl : lane.val < x.length) :
    check.prove.weighted t b planes lane minus ⦃ r => short r = short t + s * ((if minus then -1 else 1) * x.getD lane.val 0) ⦄ := by
  have lb : b.val.length = m := by simpa using congrArg List.length hb
  have := planes.property
  have lp := hp.1
  unfold check.prove.weighted check.prove.weighted_loop
  refine spec_bind (div_ok _ _ (by simp; omega)) fun count ec => ?_
  have ec : count.val = x.length := by rw [ec, Slice.len_val, Slice.len_val, Slice.length, Slice.length, lb, hp.div h0]
  refine index_loop _ (fun k (r : Ring.Poly U32) => short r = short t + s * ((if minus then -1 else 1) *
    sm (zetaL m 17) k fun c => rd (w64 _) planes.val (c * x.length + lane.val))) _ _ _ _ (by simp) (by simp [sm]) ?_ ?_
  · intro c it it' u hc nx hu
    have hc : c.val < m := by simpa [lb] using hc
    have := place_lt hc hl
    simp only [check.prove.weighted_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [ec]; omega)) fun i ei => spec_bind (Usize.add_spec (by rw [ec] at ei; omega)) fun j ej => ?_
    rw [ei, ec] at ej
    refine spec_bind (slice_at planes j (by omega)) fun v hv => spec_bind (Pₘ := fun r : U32 => num (Lam 17) (·.val) r = w64 _ v) ?_ fun k hk => ?_
    · simp only [lift, spec_ok, num, UScalar.cast_val_eq]
      exact cast_mod_pow (two_pow_L (show 17 ≤ 32 by omega)) _
    refine spec_bind (lend_array u) ?_
    rintro ⟨q, back⟩ ⟨hq, hback⟩
    refine spec_bind (slice_at b c (by omega)) fun a ha =>
      spec_bind (Pₘ := fun r : U32 => num (Lam 17) (·.val) r = (if minus then -1 else 1) * w64 _ v) ?_ fun k' hk' => ?_
    · cases minus
      · simpa using hk
      · refine spec_mono (core.num.U32.wrapping_neg_spec k) fun r hr => ?_
        have := k.hBounds
        rw [← hk, num, num, hr, cast_mod_pow (two_pow_L (by omega)), Nat.cast_sub (by simp at this ⊢; omega), Nat.cast_pow, Nat.cast_ofNat,
          two_pow_L (by omega)]
        simp
    refine spec_bind (add_scaled_spec laws32 q a k' (by rw [hq, len_array]; simp)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e1 : short a = zetaL m 17 ^ c.val * s := by
      rw [← ha.rd short, ← rd_getD, hb, List.map_map, Check.Proof.getD_range_map, if_pos hc]; rfl
    have e2 : short (back r) = short u + short a * num (Lam 17) (·.val) k' := by
      simp only [short, ev]
      rw [hback r (by rw [hr.1, hq, len_array]), mul_comm, ← sm_mul, ← sm_add]
      exact sm_congr fun i _ => by rw [hr.2, hq, mul_comm]
    rw [e2, hu, e1, hk', sm_succ, ← ej, hv.rd]
    ring
  · intro it it' u nx hu
    simp only [check.prove.weighted_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, ← hp.lane hl, laneAt, Slice.len_val, Slice.length, lb]

theorem add_turned_spec (W : Words64) (h0 : 0 < m) {s : Lam 17} {x} (sum b : Slice (Ring.Poly U32)) (left : Slice U64) (i : Usize)
    (hb : b.val.map short = ((List.range m).map (zetaL m 17 ^ ·)).map (· * s)) (hp : Points m left.val x) (hl : sum.val.length = x.length)
    (hd : 256 ∣ x.length) (hx : x.length < 2 ^ 60) (hi : i.val < 256) : check.prove.add_turned sum b left i ⦃ r => r.val.length = sum.val.length ∧
      ∀ j < x.length, rd short r.val j = rd short sum.val j + s * turned x j i.val ⦄ := by
  unfold check.prove.add_turned check.prove.add_turned_loop
  refine spec_mono (put_loop short (·.val) _ 0 (fun j => rd short sum.val j + s * turned x j i.val) _ _ sum (by simp) (by simp) ?_ ?_)
    fun r h => ⟨h.1, fun j hj => by rw [h.2, if_pos (by simp; omega)]; rfl⟩
  · intro j it it' t _ hj nx lt ht
    have hj : j.val < x.length := by simpa [hl] using hj
    simp only [check.prove.add_turned_loop.body, nx, bind_tc_ok]
    refine spec_bind (rem_ok _ _ (by simp)) fun i1 e1 => spec_bind (sub_ok _ _ (by simp at e1; omega)) fun i2 e2 => ?_
    refine spec_bind (add_ok W _ _ (by omega)) fun i3 e3 => spec_bind (rem_ok _ _ (by simp)) fun i4 e4 => ?_
    refine spec_bind (add_ok W _ _ (by simp at e4; omega)) fun k ek => spec_bind (slice_lend t j (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hback⟩
    have ek : k.val = j.val - j.val % 256 + (j.val + i.val) % 256 := by simp at e1 e4; omega
    refine spec_bind (rem_ok _ _ (by simp)) fun i5 e5 => spec_bind (add_ok W _ _ (by simp at e5; omega)) fun i6 e6 => ?_
    refine spec_bind (weighted_spec h0 a b left k _ hb hp (by omega)) fun u hu => (spec_ok _).2 ⟨_, u, rfl, by simpa using hback u, ?_⟩
    rw [hu, ← ha.rd short, ht _ (.inr (by omega)), turned, ek]
    congr 3
    simp only [decide_eq_true_eq, nums.1, e6, e5]
    split_ifs <;> first | rfl | (simp at *; omega)
  · intro it it' t nx
    simp only [check.prove.add_turned_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem unwind_spec (I : Law) {w b} (h : Weighted m w b) (hw : 0 < w.length) (x : Slice lam.Lam) (o : lam.Lam) (L : ℕ → Lam 17) (lx : x.val.length = 256)
    (hx : ∀ k < 256, rd (elL 17) x.val k = L k - w.getD 0 0 * L (k + 1)) (hL : L 256 = -(elL 17 o * ∑ k ∈ range 256, w.getD 0 0 ^ k * (L k - w.getD 0 0 * L (k + 1)))) :
    check.prove.unwind x b o ⦃ r => r.val.length = 256 ∧ ∀ k < 256, rd (elL 17) r.val k = L k ⦄ := by
  have lp : b.powers.val.length = 257 := by simpa using congrArg List.length h.powers
  unfold check.prove.unwind check.prove.unwind_loop
  step as ⟨s, es⟩
  have es : s.val = b.powers.val.take 256 := by simpa [List.slice] using es
  refine spec_bind (I.dot s x (by simp) (by simp) (by simp [es, lp, lx])) fun l hl => spec_bind (times17 _ _) fun l1 hl1 => ?_
  refine spec_bind (minus17 _ _) fun n hn => ?_
  have e : elL 17 l = ∑ k ∈ range 256, w.getD 0 0 ^ k * (L k - w.getD 0 0 * L (k + 1)) := by
    rw [hl.2, Check.Proof.dot_getD _ _ (n := 256) (by simp [lx])]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [rd_getD, rd_getD, hx k hk, es, rd_take, if_pos hk, ← rd_getD, h.powers, Check.Proof.getD_range_map, if_pos (by omega)]
  have hn : elL 17 n = L 256 := by rw [hn, hl1, e, (lam_zero 17).2, hL]; ring
  refine spec_bind (Pₘ := fun r => r.1.val.length = 256 ∧ ∀ k < 256, rd (elL 17) r.1.val k = L k) (index_loop _
    (fun j (r : Slice lam.Lam × lam.Lam) => r.1.val.length = 256 ∧ elL 17 r.2 = L (256 - j) ∧
      ∀ k < 256, rd (elL 17) r.1.val k = if 256 - j ≤ k then L k else rd (elL 17) x.val k) _ _ _ _ (by simp)
    ⟨lx, hn, fun k hk => by rw [if_neg (by simp; omega)]⟩ ?_ ?_) ?_
  · rintro j it it' ⟨t, u⟩ hj nx ⟨l1, l2, l3⟩
    have hj : j.val < 256 := by simpa using hj
    simp only [check.prove.unwind_loop.body, nx, bind_tc_ok]
    refine spec_bind (vec_el h.drawn _ (by simpa using hw)) fun z hz => spec_bind (times17 _ _) fun v hv => spec_bind (sub_ok _ _ (by simp; omega)) fun i ei => ?_
    have ei : i.val = 255 - j.val := by simpa using ei
    refine spec_bind (slice_at t i (by dsimp only at l1; omega)) fun a ha => spec_bind (plus17 _ _) fun q hq => spec_bind (sub_ok _ _ (by simp; omega)) fun i1 e1 => ?_
    have e1 : i1.val = i.val := by simpa [ei] using e1
    have hq : elL 17 q = L i.val := by
      rw [hq, hv, hz, l2, ← ha.rd (elL 17), l3 _ (by omega), if_neg (by omega), hx _ (by omega), show 256 - j.val = i.val + 1 by omega]
      simp; ring
    refine spec_bind (slice_put t i1 q (by dsimp only at l1; omega)) fun r hr => (spec_ok _).2
      ⟨_, rfl, by simpa [hr] using l1, by rw [hq, show i.val = 256 - (j.val + 1) by omega], fun k hk => ?_⟩
    dsimp only at l1 ⊢
    rw [hr, rd_set, e1]
    split
    · next c => rw [hq, if_pos (by omega), c.1]
    · next c => rw [l3 k hk]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨t, u⟩ nx ⟨l1, l2, l3⟩
    simp only [check.prove.unwind_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, fun k hk => by rw [l3 k hk, if_pos (by simp)]⟩
  rintro ⟨r, u⟩ hr
  exact spec_bind (I.wipe u) fun _ _ => (spec_ok _).2 hr

end Refine.SeedEngineFirm.Prove.Stars
