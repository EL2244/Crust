import Refine.Frazil.Proof.Draw.AddKit
/-! # The pieces of r added to their sums -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Add
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem rounded (v : ℕ) : (2 * P * v + 2 ^ 17) / (2 * 2 ^ 17) = P / 2 ^ 17 * v + (v * (P % 2 ^ 17) + 2 ^ 16) / 2 ^ 17 := by
  norm_num [P, q]; omega
omit X in
theorem rounded_on {n : ℕ} (h : n = 17 ∨ n = 18) (v : ℕ) :
    (2 * P * v + 2 ^ n) / (2 * 2 ^ n) = P / 2 ^ n * v + (v * (P % 2 ^ n) + 2 ^ (n - 1)) / 2 ^ n := by
  rcases h with rfl | rfl <;> norm_num [P, q] <;> omega
omit X in
theorem four_lt (σ : Source) (a s : ℕ) : σ.four a s < 2 ^ 32 := by
  have := number_lt (read (σ.tape a) (4 * s) 4)
  simpa [Mldsa.read, Source.four] using this
omit X in
theorem joined (k lo hi z u x y : ℕ) :
    lo + z * (x % k) + u * (y % k) + k * (hi + z * (x / k) + u * (y / k)) = lo + k * hi + z * x + u * y := by
  conv_rhs => rw [← Nat.mod_add_div x k, ← Nat.mod_add_div y k]
  ring
omit X in
theorem tossed_le (m u v k : ℕ) (h : 0 < k) : (m * (u % k) + v % k) / k ≤ m := by
  have a := Nat.mul_le_mul_left m (Nat.mod_lt u h).le
  have b := Nat.mod_lt v h
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 ?_)
  rw [Nat.succ_mul]; omega
omit X in
theorem three_step {M lo hi lo' hi' z u h0 h1 h2 h3 c wp wm A : ℕ} {y w : ZMod M} (e1 : lo' = lo + z * h0 + u * h2) (e2 : hi' = hi + z * h1 + u * h3)
    (lz : z < 2 ^ 18) (lu : u ≤ 2 ^ 18) (hs : h0 < 2 ^ 25 ∧ h1 < 2 ^ 25 ∧ h2 < 2 ^ 25 ∧ h3 < 2 ^ 25) (q1 : ((lo + 2 ^ 25 * hi : ℕ) : ZMod M) = y)
    (q2 : lo ≤ 2 ^ 49 + c * 2 ^ 44) (q3 : hi ≤ c * 2 ^ 44) (a0 : h0 = wp * A % M % 2 ^ 25) (a1 : h1 = wp * A % M / 2 ^ 25) (a2 : h2 = wm % 2 ^ 25)
    (a3 : h3 = wm / 2 ^ 25) (b1 : (wp : ZMod M) = w) (b2 : (wm : ZMod M) = w) :
    ((lo' + 2 ^ 25 * hi' : ℕ) : ZMod M) = y + (A * z + u : ℕ) * w ∧ lo' ≤ 2 ^ 49 + (c + 1) * 2 ^ 44 ∧ hi' ≤ (c + 1) * 2 ^ 44 := by
  have := Nat.mul_le_mul lz.le hs.1.le
  have := Nat.mul_le_mul lz.le hs.2.1.le
  have := Nat.mul_le_mul lu hs.2.2.1.le
  have := Nat.mul_le_mul lu hs.2.2.2.le
  refine ⟨?_, by omega, by omega⟩
  rw [← q1, e1, e2, a0, a1, a2, a3, joined]
  push_cast [ZMod.natCast_mod, b1, b2]
  ring
omit X in
theorem halves_at {l : List U64} {a b c d : ℕ} (h : nats l = [a, b, c, d]) : nth l 0 = a ∧ nth l 1 = b ∧ nth l 2 = c ∧ nth l 3 = d := by
  simp [nth, h]

theorem add_r_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) {a y c count : ℕ} (hc : c < 2 ^ 14) (words : Slice U64) (w : draw.Weights)
    (s : draw.Sums) (hw : IsWeights σ p (y % p.slots.val) a count w) (hs : SumR σ p y a c s.ring.val s.low.val s.high.val)
    (hx : Holds σ a words.val (attemptAt y + 320) (if Three p then 64 else 128)) : draw.Task.add_r t words w s ⦃ t' s' =>
      Ready σ p t' ∧ s' = { s with ring := s'.ring, low := s'.low, high := s'.high } ∧
      SumR σ p y (a + 1) (c + 1) s'.ring.val s'.low.val s'.high.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, de, dg, bits, b17, m1, m2, -⟩ := G.sizes
  have d8 : σ.deg ≤ 8 := by rcases dg with e | e | e <;> omega
  have small := Proof.small_on G.listed
  have ring (a : Usize) (h : a.val < 2) := And.intro (Proof.ring_spec p a h) (Proof.scale_spec p a)
  have wl : 128 ≤ words.val.length ∧ words.val.length ≤ 256 := by have := hx.1; split at this <;> omega
  have xl := ht.x
  have n256 := N_val
  obtain ⟨⟨rl, hr⟩, ll, hl, hh⟩ := hs
  unfold draw.Task.add_r
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, ht.fixed.1]
  refine spec_bind (split_spec words _ t.x.slice 32 le_rfl (by simp [core.num.U32.MAX]; rfl) (by show _ ≤ t.x.val.length; omega))
    fun v ⟨v1, v2⟩ => ?_
  have vl : v.val.length = 640 := v1.trans xl
  refine spec_bind (flat_spec _ (by rw [deref_val]; show v.val.length < _; omega)) fun x hx' => ?_
  have ex : x.val = flat v.val := by rw [hx', deref_val]; rfl
  have fl : x.val.length = 1280 := by rw [ex, flat_length, vl]
  have four : ∀ i < 2 * words.val.length, nth x.val i = σ.four a (4 * (attemptAt y + 320) + i) := fun i hi => by
    rw [ex, v2 i hi, hx.2 _ (by have := hx.1; omega), half_word _ _ _ _ le_rfl]
    exact Nat.mod_eq_of_lt (four_lt σ a _)
  refine spec_bind (ring 0#usize (by simp)).1 fun n hn => ?_
  replace hn : n.val = ringBits p 0 := hn
  refine spec_bind (slice_to x _ (by omega)) fun x0 h0 => ?_
  refine spec_bind small fun e he => ?_
  have em : e.m.val = σ.deg := he.2.1.trans de.symm
  refine spec_bind (add_planes_spec s.ring.slice x0 e.m w.ring (by omega) (by rw [em]; exact rl) (by rw [h0, List.length_take]; omega))
    fun r ⟨r1, r2⟩ => ?_
  have ready : Ready σ p { t with p := p, x := ⟨v⟩ } := ⟨⟨rfl, ht.fixed.2⟩, ht.pieces, ht.m, ht.large, ht.weights, vl⟩
  have planes : r.val.length = σ.deg * 256 ∧ ∀ i < 256, along (genG σ.deg 32) σ.deg (fun d => nth r.val (256 * d + i)) =
      formTo σ σ.set (pointG σ.deg 32) (slotG σ.keys.terms 32 (y % p.slots.val)) 0 (σ.r y i) (a + 1) := by
    refine ⟨r1.trans rl, fun i hi => ?_⟩
    refine (along_add (Proof.two_pow_G _ le_rfl) _ _ fun d hd => r2 d (by omega) i hi).trans (Eq.trans ?_ (formTo_free ..).symm)
    rw [hw.ring.2, ← hr i hi, h0, nth_take _ (by omega), four i (by omega)]
    rfl
  obtain ⟨h0', h1', h2', h3'⟩ := halves_at hw.halves
  have room : ∀ i < 256, nth s.low.val i < 2 ^ 63 ∧ nth s.high.val i < 2 ^ 63 := fun i hi => by have := (hh i hi).2; omega
  have wm := hw.m
  rw [is_three, bind_tc_ok]
  split
  · have h3 : Three p := of_decide_eq_true ‹_›
    have hb : halfBits p = 25 := if_pos h3
    have big : P < 2 ^ 49 := ht.large.range.2
    have lw := Nat.mod_lt (w.m.val * (P / 2 ^ ringBits p 0)) (show 0 < P by norm_num [P])
    rw [three_m h3] at wm
    rw [hb] at h0' h1' h2' h3'
    refine spec_bind (to_mut _ _ (by omega)) fun ⟨lo, back⟩ ⟨lo1, lo2⟩ => ?_
    refine spec_bind (to_mut _ _ (by omega)) fun ⟨hi', back'⟩ ⟨hi1, hi2⟩ => ?_
    refine spec_bind (slice_to x _ (by omega)) fun x1 h1 => ?_
    have hs : ∀ j < 4, nth w.halves.val j < 2 ^ 25 := fun j hj => by
      have := wm.1
      interval_cases j <;> omega
    refine spec_bind (add_rounded_spec lo hi' x1 n w.halves (hn ▸ b17 h3) ⟨lo1 ▸ ll, hi1 ▸ hl, by rw [h1, List.length_take]; omega⟩ hs
      (lo1 ▸ hi1 ▸ room)) fun ⟨lo', hi''⟩ ⟨k1, k2, k⟩ => (spec_ok _).2 ⟨ready, rfl, planes, ?_⟩
    dsimp only
    rw [lo2 _ (k1.trans ll.symm), hi2 _ (k2.trans hl.symm)]
    refine ⟨k1, k2, fun i hi => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hh i hi
    obtain ⟨e1, e2⟩ := k i hi
    have fr : nth x.val i = σ.r y i a := four i (by omega)
    rw [lo1, h1, nth_take _ (by omega), fr] at e1
    rw [hi1, h1, nth_take _ (by omega), fr] at e2
    rw [hn] at e1 e2
    have piece : secondPiece σ p y i a = P / 2 ^ ringBits p 0 * (σ.r y i a % 2 ^ ringBits p 0) +
        (σ.r y i a % 2 ^ ringBits p 0 * (P % 2 ^ ringBits p 0) + 2 ^ (ringBits p 0 - 1)) / 2 ^ ringBits p 0 := by
      rw [secondPiece, if_pos h3, near, ZMod.val_natCast, rounded_on (b17 h3)]
    have pw : 2 ^ ringBits p 0 ≤ 2 ^ 18 := Nat.pow_le_pow_right two_pos (by have := b17 h3; omega)
    have lr := Nat.mod_lt (σ.r y i a) (Nat.two_pow_pos (ringBits p 0))
    have lt := (rounded_under (by omega) lr).trans pw
    rw [three_m h3, hb] at q1 ⊢
    rw [formTo_free, piece]
    exact three_step e1 e2 (lr.trans_le pw) lt ⟨hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega)⟩ q1 q2 q3 h0' h1' h2' h3'
      wm.2 wm.2
  · have two : ¬ Three p := fun h3 => ‹¬ _› (decide_eq_true h3)
    have hb : halfBits p = 14 := if_neg two
    have wl : words.val.length = 256 := hx.1.trans (by rw [if_neg two])
    have em : t.m.m.val = M₀ p := ht.m.value.trans (two_m two)
    rw [two_m two] at wm
    rw [hb] at h2' h3'
    refine spec_bind (to_mut _ _ (by omega)) fun ⟨lo, back⟩ ⟨lo1, lo2⟩ => ?_
    refine spec_bind (to_mut _ _ (by omega)) fun ⟨hi', back'⟩ ⟨hi1, hi2⟩ => ?_
    have := usize_big
    step as ⟨j, hj⟩
    refine spec_bind (slice_to x _ (by omega)) fun x1 h1 => ?_
    have hs : nth w.halves.val 2 < 2 ^ 14 ∧ nth w.halves.val 3 < 2 ^ 14 := by have := wm.1; omega
    rw [ht.fixed.2.2.1]
    refine spec_bind (add_tossed_spec lo hi' x1 n t.m.m w.halves (hn ▸ bits) (by omega) ⟨lo1 ▸ ll, hi1 ▸ hl, by rw [h1, List.length_take]; omega⟩ hs
      (lo1 ▸ hi1 ▸ room)) fun ⟨lo', hi''⟩ ⟨k1, k2, k⟩ => (spec_ok _).2 ⟨?_, rfl, planes, ?_⟩
    · exact ⟨⟨rfl, ht.fixed.2.1, rfl, ht.fixed.2.2.2⟩, ht.pieces, ht.m, ht.large, ht.weights, vl⟩
    dsimp only
    rw [lo2 _ (k1.trans ll.symm), hi2 _ (k2.trans hl.symm)]
    refine ⟨k1, k2, fun i hi => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hh i hi
    obtain ⟨e1, e2⟩ := k i hi
    have piece : (t.m.m.val * (nth x1.val i % 2 ^ n.val) + nth x1.val (256 + i) % 2 ^ n.val) / 2 ^ n.val = secondPiece σ p y i a := by
      rw [secondPiece, if_neg two, scaled, ZMod.val_natCast, ZMod.val_natCast, em, hn, h1, nth_take _ (by omega), nth_take _ (by omega),
        four i (by omega), four (256 + i) (by omega), show 4 * (attemptAt y + 320) + (256 + i) = 4 * (attemptAt y + 384) + i by omega]
      rfl
    have le : secondPiece σ p y i a ≤ 2 ^ 28 := piece ▸ (tossed_le _ _ _ _ (by positivity)).trans (by omega)
    rw [piece, lo1] at e1
    rw [piece, hi1] at e2
    have := Nat.mul_le_mul le hs.1.le
    have := Nat.mul_le_mul le hs.2.le
    refine ⟨?_, by omega, by omega⟩
    have join := joined (2 ^ 14) (nth s.low.val i) (nth s.high.val i) 0 (secondPiece σ p y i a) 0 w.m.val
    simp only [Nat.zero_mul, Nat.add_zero] at join
    rw [two_m two, hb] at q1 ⊢
    rw [formTo_free, ← q1, e1, e2, h2', h3', join]
    push_cast [wm.2]
    ring

end Refine.Frazil.Draw
