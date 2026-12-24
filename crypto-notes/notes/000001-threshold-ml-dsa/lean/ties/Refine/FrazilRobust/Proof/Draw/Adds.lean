import Refine.FrazilRobust.Proof.Draw.Kernels
/-! # The pieces of one set added to the sums of an attempt or a kit -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

theorem add_mu_spec (R : Sound aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a block : Usize)
    (h : a.val < σ.keys.sets.val.length) {y c slot : ℕ} (hy : y < 2 ^ 20) (hc : c < 2 ^ 14) (first : block.val = attemptAt y) (words : Slice U64)
    (w : draw.Weights) (s : draw.Sums) (hw : IsWeights σ slot a.val (lanes p + 1) w) (hs : SumMu σ p y a.val c s.mask.val s.lanes.val)
    (hx : Draw.Holds σ a.val words.val (attemptAt y) 320) : draw.Task.add_mu t (a, block) words w s ⦃ t' s' =>
      Ready σ p t' ∧ s' = { s with mask := s'.mask, lanes := s'.lanes } ∧ SumMu σ p y (a.val + 1) (c + 1) s'.mask.val s'.lanes.val ⦄ := by
  have top := Refine.SeedEngine.Proof.usize_max R.words
  obtain ⟨l2, l9, -⟩ := G.sizes
  have xl : t.x.slice.val.length = 640 := ht.x
  have cq : c * q ^ 2 + q ^ 2 ≤ 2 ^ 14 * q ^ 2 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  have wq : ∀ j ≤ lanes p, nth w.q.val j < q ∧ (nth w.q.val j : Fq) = weightOf σ σ.set pointQ (-(j : Fq)) a.val :=
    fun j hj => by rw [nth_eq]; exact hw.q j (by omega)
  unfold attemptAt at first
  unfold draw.Task.add_mu
  simp only [split_eq, mend_q_eq, add_scaled_eq]
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 23 := by rw [hi]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨i1, hi1⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (split_spec words i1 _ 23 (by omega) (by omega) (by rw [xl, hx.1])) fun u ⟨ul, hu⟩ => ?_
  step as ⟨i2, e2⟩
  have e2 : i2.val = 4 * attemptAt y := by unfold attemptAt; omega
  refine spec_bind (mend_q_spec R σ ha G.fit t.pieces ht.pieces a i2 h (by omega) u (by omega) fun j hj => ?_) fun v ⟨vl, hv⟩ => ?_
  · rw [hu j (by rw [hx.1]; omega), hx.2 _ (by omega), half_word _ _ _ _ (by omega), e2, string]
  have dv : (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec _)).val = v.val := by simp
  refine spec_bind (flat_spec _ (by rw [dv]; omega)) fun x hx' => ?_
  rw [dv] at hx'
  have xn : x.val.length = 1280 := by rw [hx', flat_length, vl]
  have xv : ∀ j < 1280, nth x.val j = σ.residue a.val (4 * attemptAt y + j) := fun j hj => by rw [hx', hv j hj, e2]
  have small : ∀ j < 1280, ∀ l ≤ lanes p, nth x.val j * nth w.q.val l ≤ q ^ 2 := fun j hj l hl => by
    rw [pow_two, xv j hj]; exact Nat.mul_le_mul (residue_lt ..).le (wq l hl).1.le
  have next {v j l : ℕ} (hj : j < 1280) (hl : l ≤ lanes p) (o : Near v (muTo σ y l j a.val) (q + c * q ^ 2)) :
      Near (v + nth x.val j * nth w.q.val l) (muTo σ y l j (a.val + 1)) (q + (c + 1) * q ^ 2) := by
    have := small j hj l hl
    refine ⟨?_, by have := o.2; rw [Nat.succ_mul]; omega⟩
    rw [muTo, formTo_free, Nat.cast_add, Nat.cast_mul, o.1, (wq l hl).2, xv j hj]
  rw [aget w.q 0#usize (by simp)]
  simp only [bind_tc_ok]
  have w0 : (w.q.val[(0#usize : Usize).val]!).val = nth w.q.val 0 := by rw [nth_eq]; rfl
  have ml : s.mask.slice.val.length = 1280 := hs.mask.1
  refine spec_bind (add_scaled_spec s.mask.slice x _ (by omega) fun j hj => ?_) fun m ⟨mlen, hm⟩ => ?_
  · have := small j (by omega) 0 (by omega)
    have : nth s.mask.slice.val j ≤ q + c * q ^ 2 := (hs.mask.2 j (by omega)).2
    rw [w0]; simp only [q] at *; omega
  refine spec_bind (flat_spec _ (by rw [dv]; omega)) fun x2 hx2 => ?_
  obtain rfl : x2 = x := Slice.ext _ _ (by rw [hx2, dv, hx'])
  have inside : ∀ l < lanes p, ∀ j < ceilDiv (1280 - l) (lanes p), laneStart (lanes p) l + j < 1280 := fun l hl j hj => by
    have := laneStart_le (lanes p) (by omega) l hl l2
    rw [laneStart_succ] at this; omega
  refine spec_bind (add_lanes_spec s.lanes.slice x2 t.lanes w.q (by rw [ht.lanes]; omega) hs.lane.1 xn ?_) fun k ⟨kl, hk⟩ => ?_
  · rw [ht.lanes]
    intro l hl j hj
    have := small _ (inside l hl j hj) (1 + l) (by omega)
    have : nth s.lanes.slice.val (laneStart (lanes p) l + j) ≤ q + c * q ^ 2 := (hs.lane.2 l hl j hj).2
    simp only [q] at *; omega
  rw [ht.lanes] at hk
  refine (spec_ok _).2 ⟨⟨ht.lanes, ht.pieces, ht.m, ht.q, ht.large, vl⟩, rfl, ⟨mlen.trans ml, fun j hj => ?_⟩, kl, fun l hl j hj => ?_⟩
  · show Near (nth m.val j) _ _
    rw [hm j, if_pos (by omega), w0]
    exact next hj (by omega) (hs.mask.2 j hj)
  · show Near (nth k.val _) _ _
    rw [hk l hl j hj, Nat.add_comm 1 l]
    exact next (inside l hl j hj) (by omega) (hs.lane.2 l hl j hj)

omit X in
theorem add_r_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {slot a y c count : ℕ} (hc : c < 2 ^ 14) (words : Slice U64) (w : draw.Weights)
    (s : draw.Sums) (hw : IsWeights σ slot a count w) (hs : SumR σ slot y a c s.ring.val s.low.val s.high.val)
    (hx : Draw.Holds σ a words.val (attemptAt y + 320) 64) : draw.Task.add_r t words w s ⦃ t' s' =>
      Ready σ p t' ∧ s' = { s with ring := s'.ring, low := s'.low, high := s'.high } ∧
      SumR σ slot y (a + 1) (c + 1) s'.ring.val s'.low.val s'.high.val ⦄ := by
  obtain ⟨-, -, -, dg, d8, -⟩ := G.sizes
  have wl : words.val.length = 128 := hx.1
  have xl := ht.x
  have n256 := N_val
  obtain ⟨⟨rl, hr⟩, ll, hl, hh⟩ := hs
  unfold draw.Task.add_r
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, split_eq, add_planes_eq, add_rounded_eq]
  refine spec_bind (split_spec words _ t.x.slice 32 le_rfl (by simp [core.num.U32.MAX]; rfl) (by show _ ≤ t.x.val.length; omega))
    fun v ⟨v1, v2⟩ => ?_
  have vl : v.val.length = 640 := v1.trans xl
  refine spec_bind (flat_spec _ (by rw [deref_val]; show v.val.length < _; omega)) fun x hx' => ?_
  have ex : x.val = flat v.val := by rw [hx', deref_val]; rfl
  have fl : x.val.length = 1280 := by rw [ex, flat_length, vl]
  have four : ∀ i < 256, nth x.val i = σ.r y i a := fun i hi => by
    rw [ex, v2 i (by omega), hx.2 _ (by omega), half_word _ _ _ _ le_rfl]
    exact Nat.mod_eq_of_lt (four_lt σ a _)
  step as ⟨m, em⟩
  have em : m.val = σ.deg := by rw [em, vec_len_val, rl, n256]; omega
  refine spec_bind (slice_to x _ (by omega)) fun x0 h0 => ?_
  refine spec_bind (add_planes_spec s.ring.slice x0 m w.ring (by omega) (by rw [em]; exact rl) (by rw [h0, List.length_take]; omega))
    fun r ⟨r1, r2⟩ => ?_
  obtain ⟨h0', h1', h2', h3'⟩ := halves_at hw.halves
  have room : ∀ i < 256, nth s.low.val i < 2 ^ 63 ∧ nth s.high.val i < 2 ^ 63 := fun i hi => by have := (hh i hi).2; omega
  have wm := hw.large
  have big : P < 2 ^ 49 := ht.m.range.2
  have lw := Nat.mod_lt (w.p.val * (P / 2 ^ 17)) (show 0 < P by norm_num [P])
  refine spec_bind (to_mut _ _ (by omega)) fun ⟨lo, back⟩ ⟨lo1, lo2⟩ => ?_
  refine spec_bind (to_mut _ _ (by omega)) fun ⟨hi', back'⟩ ⟨hi1, hi2⟩ => ?_
  refine spec_bind (slice_to x _ (by omega)) fun x1 h1 => ?_
  have hs : ∀ j < 4, nth w.halves.val j < 2 ^ 25 := fun j hj => by
    have := wm.1
    interval_cases j <;> omega
  refine spec_bind (add_rounded_spec lo hi' x1 _ w.halves (.inl BITS_val) ⟨lo1 ▸ ll, hi1 ▸ hl, by rw [h1, List.length_take]; omega⟩ hs
    (lo1 ▸ hi1 ▸ room)) fun ⟨lo', hi''⟩ ⟨k1, k2, k⟩ => (spec_ok _).2 ⟨⟨ht.lanes, ht.pieces, ht.m, ht.q, ht.large, vl⟩, rfl,
      ⟨r1.trans rl, fun i hi => ?_⟩, ?_⟩
  · refine (along_add (SeedEngine.Proof.two_pow_G _ (by norm_num)) _ _ fun d hd => r2 d (by omega) i hi).trans (Eq.trans ?_ (formTo_free ..).symm)
    rw [hw.ring.2 17 (by norm_num), ← hr i hi, h0, nth_take _ (by omega), four i hi]
    rfl
  dsimp only
  rw [lo2 _ (k1.trans ll.symm), hi2 _ (k2.trans hl.symm)]
  refine ⟨k1, k2, fun i hi => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hh i hi
  obtain ⟨e1, e2⟩ := k i hi
  rw [lo1, h1, nth_take _ (by omega), four i hi] at e1
  rw [hi1, h1, nth_take _ (by omega), four i hi] at e2
  have lr := Nat.mod_lt (σ.r y i a) (show 0 < 2 ^ 17 by norm_num)
  rw [BITS_val] at e1 e2
  rw [formTo_free, near, ZMod.val_natCast, Draw.rounded]
  exact three_step e1 e2 (lr.trans (by norm_num)) ((rounded_under (by norm_num) lr).trans (by norm_num)) ⟨hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega)⟩ q1 q2 q3 h0' h1' h2' h3' wm.2 wm.2

omit X in
theorem fold_spec (t : draw.Task) (ht : Ready σ p t) (G : Good σ p) {slot y a c : ℕ} (s : draw.Sums) (hs : Summed σ p slot y a c s) :
    draw.Task.fold t s ⦃ s' => Summed σ p slot y a 0 s' ∧ (∀ i < 1280, nth s'.mask.val i < q ∧ nth s'.lanes.val i < q) ∧
      ∀ i < 256, nth s'.low.val i < P ∧ nth s'.high.val i = 0 ⦄ := by
  have range := ht.m.range
  have half := HALF_val
  obtain ⟨l2, l9, -⟩ := G.sizes
  unfold draw.Task.fold
  simp only [mut_eq, bind_tc_ok, Std.uncurry_apply_pair, fold_q_eq, fold_halves_eq]
  refine spec_bind (fold_q_spec _) fun a1 h1 => spec_bind (fold_q_spec _) fun a2 h2 => ?_
  refine spec_bind (fold_halves_spec ht.m _ half.le _ _ ⟨hs.r.halves.1, hs.r.halves.2.1⟩) fun ⟨lo, hi⟩ ⟨l1, l2, h3⟩ => (spec_ok _).2 ?_
  obtain ⟨m1, m2⟩ := nth_map h1
  obtain ⟨p1, p2⟩ := nth_map h2
  have lm : s.mask.slice.val.length = 1280 := hs.mu.mask.1
  have lp : s.lanes.slice.val.length = 1280 := hs.mu.lane.1
  have q0 : 0 < q := by decide
  rw [half] at h3
  refine ⟨⟨⟨⟨m1.trans lm, fun k hk => ?_⟩, p1.trans lp, fun l hl j hj => ?_⟩, hs.r.ring, l1, l2, fun i hi' => ?_⟩, fun i hi' => ⟨?_, ?_⟩, fun i hi' => ?_⟩
  · exact m2 k (lm ▸ hk) ▸ (hs.mu.mask.2 k hk).fold q0 _
  · have := laneStart_le (lanes p) (by omega) l hl (by omega)
    rw [laneStart_succ] at this
    exact p2 (laneStart (lanes p) l + j) (by omega) ▸ (hs.mu.lane.2 l hl j hj).fold q0 _
  · obtain ⟨e1, e2⟩ := h3 i hi'
    have := Nat.mod_lt (nth s.low.slice.val i + 2 ^ 25 * nth s.high.slice.val i) (show 0 < P by omega)
    refine ⟨?_, (show nth lo.val i ≤ _ by omega), (show nth hi.val i ≤ _ by omega)⟩
    rw [← (hs.r.halves.2.2 i hi').1]
    show ((nth lo.val i + _ * nth hi.val i : ℕ) : ZMod P) = _
    rw [e1, e2, Nat.mul_zero, Nat.add_zero, ZMod.natCast_mod]; rfl
  · exact (m2 i (lm ▸ hi')).trans_lt (Nat.mod_lt _ q0)
  · exact (p2 i (lp ▸ hi')).trans_lt (Nat.mod_lt _ q0)
  · obtain ⟨e1, e2⟩ := h3 i hi'
    exact ⟨(show nth lo.val i < _ from e1 ▸ Nat.mod_lt _ (by omega)), e2⟩

omit X in
theorem _root_.Refine.Frazil.Draw.Holds.part {a block n : ℕ} {l : List U64} (h : Draw.Holds σ a l block n) (i k : ℕ) (hi : i + k ≤ n) :
    Draw.Holds σ a ((l.drop (2 * i)).take (2 * k)) (block + i) k := by
  have := h.1
  refine ⟨by simp; omega, fun j hj => ?_⟩
  rw [nth_take _ hj, nth_drop, h.2 _ (by omega), show 16 * block + 8 * (2 * i + j) = 16 * (block + i) + 8 * j by omega]

theorem add_attempt_spec (R : Sound aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a block : Usize)
    (h : a.val < σ.keys.sets.val.length) {slot y : ℕ} (hy : y < 2 ^ 20) (first : block.val = attemptAt y) (words : Slice U64) (w : draw.Weights)
    (s : draw.Sums) (hw : IsWeights σ slot a.val (lanes p + 1) w) (hs : Summed σ p slot y a.val (a.val % 2 ^ 14) s)
    (hx : Draw.Holds σ a.val words.val (attemptAt y) 384) : draw.Task.add_attempt t (a, block) words w s ⦃ t' s' =>
      Ready σ p t' ∧ Summed σ p slot y (a.val + 1) ((a.val + 1) % 2 ^ 14) s' ⦄ := by
  have hc : a.val % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
  have eR : frazil.sources.R.val = 320 := by simp [frazil.sources.R]
  have s20 := G.sizes.2.2.1
  have mx := Refine.SeedEngine.Proof.usize_max G.words
  have wl := hx.1
  unfold draw.Task.add_attempt
  step as ⟨i, hi⟩
  refine spec_bind (slice_to words i (by omega)) fun u hu => ?_
  refine spec_bind (add_mu_spec R ha G t ht a block h hy hc first u w s hw hs.mu
    (by rw [hu, hi, eR]; exact hx.part 0 320 (by omega))) fun ⟨t1, s1⟩ ⟨ht1, e1, mu⟩ => ?_
  step as ⟨i1, hi1⟩
  step as ⟨u1, hu1, _⟩
  refine spec_bind (add_r_spec (slot := slot) (y := y) G t1 ht1 hc u1 w s1 hw (by rw [e1]; exact hs.r) ?_) fun ⟨t2, s2⟩ ⟨ht2, e2, sr⟩ => ?_
  · have := hx.part 320 64 (by omega)
    rwa [List.take_of_length_le (by simp; omega), ← eR, ← hi1, ← hu1, eR] at this
  have sum : Summed σ p slot y (a.val + 1) (a.val % 2 ^ 14 + 1) s2 := ⟨by rw [e2]; exact mu, sr⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (Pₘ := fun r : Usize => r.val = 2 ^ 14) (by unfold draw.SPAN; simpa only [frazil.draw.SPAN, frazil.draw.MOST, draw.MOST] using span_spec G.words)
    fun i3 hi3 => ?_
  step as ⟨b1, hb1⟩
  split
  · have z : (a.val + 1) % 2 ^ 14 = 0 := by rw [← hi2, ← hi3, ← hb1]; assumption
    refine spec_bind (fold_spec t2 ht2 G s2 sum) fun s4 h4 => (spec_ok _).2 ⟨ht2, z ▸ h4.1⟩
  · have z : (a.val + 1) % 2 ^ 14 ≠ 0 := by rw [← hi2, ← hi3, Ne, ← hb1]; assumption
    exact (spec_ok _).2 ⟨ht2, (show (a.val + 1) % 2 ^ 14 = a.val % 2 ^ 14 + 1 by omega) ▸ sum⟩

omit X in
theorem Kitted.congr {s : ℕ} {B : List ℕ} {reach reach' : ℕ → ℕ} {k : draw.Kits} (hk : Kitted σ s B reach k) (e : ∀ i < B.length, reach' i = reach i) :
    Kitted σ s B reach' k := ⟨⟨hk.masks.1, fun i hi => e i hi ▸ hk.masks.2 i hi⟩, hk.scaled.1, fun i hi => e i hi ▸ hk.scaled.2 i hi⟩

theorem add_kit_spec (R : Sound aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a b : Usize)
    (h : a.val < σ.keys.sets.val.length) {s count : ℕ} {B : List ℕ} {reach : ℕ → ℕ} (pair : Slice U64) (w : draw.Weights) (k : draw.Kits) (i : Usize)
    (hi : i.val < B.length ∧ B[i.val]! < 2 ^ 20) (eb : b.val = kitAt B[i.val]!) (hw : IsWeights σ s a.val count w) (hk : Kitted σ s B reach k)
    (hr : reach i.val = a.val) (hx : Draw.Holds σ a.val pair.val (kitAt B[i.val]!) 1) : draw.Task.add_kit t (a, b) pair w k i ⦃ x k' =>
      x.val.length = 2 ∧ Kitted σ s B (Function.update reach i.val (a.val + 1)) k' ⦄ := by
  obtain ⟨-, -, few, dg, d8, -⟩ := G.sizes
  have xl : pair.val.length = 2 := hx.1
  have ml := hk.masks.1
  have sl := hk.scaled.1
  have big := ht.m.range
  unfold draw.Task.add_kit
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, turn_eq]
  have lb : b.val < 2 ^ 56 := by rw [eb, kitAt]; omega
  refine spec_bind (mend_spec R σ ha G.fit _ ht.pieces a b h pair _ P ht.m.range ht.m.bound ⟨lb, by omega⟩
    fun j hj => eb ▸ hx.2 j (by omega)) fun x ⟨x1, x2⟩ => ?_
  rw [xl] at x1 x2
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have eu : u.val = σ.eight P a.val (4 * b.val) := by rw [hu, ← nth_get]; exact x2 0 (by omega)
  have ev : v.val = σ.eight P a.val (4 * b.val + 2) := by rw [hv, ← nth_get]; exact x2 1 (by omega)
  refine spec_bind (scale_spec ht.m u v) fun ⟨value, piece⟩ ⟨v1, v2, v3⟩ => ?_
  have lv : value.val < 2 ^ 49 := by have := Nat.mod_lt u.val (show 0 < P by omega); omega
  obtain ⟨q1, q2⟩ := hr ▸ hk.masks.2 i.val hi.1
  have prod := Nat.mul_le_mul lv.le (hw.large.1.trans big.2).le
  step as ⟨old, ho⟩
  have eo : old.val = nth k.masks.val i.val := by rw [ho, nth_get]
  simp only [lift, bind_tc_ok]
  step as ⟨_, back, _, hback⟩
  step as ⟨sum, hsum⟩
  refine spec_bind (turn_spec w.ring sum piece (by omega)) fun new hnew => ?_
  step as ⟨_, back', _, hback'⟩
  subst hback hback'
  refine ⟨x1, ⟨by simpa using ml, fun j hj => ?_⟩, by simpa using sl, fun j hj => ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega)]
    split
    · subst j
      rw [Function.update_self, formTo_free, add_mul128 _ _ _ (by omega), eo]
      refine ⟨?_, by omega⟩
      rw [Nat.cast_add, q1, Nat.cast_mul, hw.large.2, v1, eu, eb]; rfl
    · rw [Function.update_of_ne ‹_›]; exact hk.masks.2 j hj
  · simp only [alloc.vec.Vec.set_val_eq]
    by_cases e : j = i.val
    · subst e
      have e2 : k.scaled.val[i.val]! = sum := by rw [hsum, getElem!_pos]
      obtain ⟨e0, e3⟩ := hk.scaled.2 i.val hi.1
      rw [hr] at e3
      rw [e2] at e0 e3
      rw [Function.update_self, set_same (by omega)]
      refine ⟨fun c hc => ?_, (along_add (SeedEngine.Proof.two_pow_G _ le_rfl) _ _ fun d hd => hnew d (by omega)).trans
        (Eq.trans ?_ (formTo_free ..).symm)⟩
      · by_cases c8 : c < 8
        · rw [hnew c c8, e0 c hc, hw.ring.1 c hc]; rfl
        · rw [nth_eq, getElem!_neg _ _ (by simpa using c8)]; rfl
      · rw [hw.ring.2 32 le_rfl, e3, v2, eu, ev, eb]
        rfl
    · rw [Function.update_of_ne e, set_other _ (Ne.symm e)]
      exact hk.scaled.2 j hj

end Refine.FrazilRobust.Proof.Values
