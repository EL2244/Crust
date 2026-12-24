import Refine.Pingo.Proof.Draws.Roots
import Pingo.Squares.Proof.Programs
/-! # The unit vector from sorted values and points in the ring -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Fx
open Rust.Scalar Wd Dr latent.direction
open Refine.Pingo.Fd (low lt64 c64 c128)
open Glaze.Fx (lt128)
open Squares (isqrt isqrt_nonneg isqrt_lt le_isqrt)

abbrev Long := Std.Array U64 3#usize
abbrev Zs := zeroize.Zeroizing (Std.Array I128 258#usize)
theorem low_three (l : List U64) : low l 3 = (l[0]!).val + (l[1]!).val * 2 ^ 64 + (l[2]!).val * 2 ^ 128 := by
  simp only [Fd.low_succ, Fd.low_zero]; ring
theorem pairs_spec : PAIRS ⦃ n => n.val = 129 ⦄ := by
  have : params.DIM.val = 257 := by simp [params.DIM]
  unfold PAIRS
  step as ⟨n, h⟩
  rw [h, this]
theorem minus_long (a b : Long) : minus a b ⦃ g _ => ∃ c, low g.val 3 + low b.val 3 = low a.val 3 + 2 ^ 192 * c ⦄ := by
  unfold minus minus_loop
  refine spec_bind (Pₘ := fun r => r.2.val ≤ 1 ∧ low r.1.val 3 + low b.val 3 = low a.val 3 + 2 ^ (64 * 3) * r.2.val) ?_ ?_
  · refine index_loop _ (fun k (s : Long × U64) => s.2.val ≤ 1 ∧ low s.1.val k + low b.val k = low a.val k + 2 ^ (64 * k) * s.2.val) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o, c⟩ hi e ⟨h1, h2⟩
      have hi : i.val < 3 := by simpa using hi
      have := Fd.max128
      simp only [minus_loop.body, e, lift, bind_tc_ok]
      dsimp only at h1 h2
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have := lt64 u; have := lt64 v
      step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      step as ⟨o', ho⟩
      have w := wsub128 (UScalar.cast .U128 u) s
      rw [c128, c128] at hs
      rw [c128] at w
      rw [Nat.shiftRight_eq_div_pow] at ht
      rw [bang] at hu hv
      refine ⟨_, rfl, by dsimp only; rw [c64]; omega, ?_⟩
      dsimp only
      rw [ho, Array.set_val_eq, Fd.low_set_succ _ _ (by simpa using hi), Fd.low_succ, Fd.low_succ, Fd.pow_next, ← hu, ← hv]
      exact Fd.borrow_step (by rw [c64, c64]; omega) h2
    · rintro it it' ⟨o, c⟩ e h
      simpa [minus_loop.body, e] using h
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step as ⟨k, hk⟩
    step with Fd.neg_mask k (hk ▸ h1) as ⟨m, _⟩
    exact ⟨_, h2⟩
theorem sign_bit {x : wide.Wide} {hi lo : U128} (h : (hi.val * 2 ^ 128 + lo.val : ℤ) = wv x % 2 ^ 256) : hi.val < 2 ^ 127 ↔ 0 ≤ wv x := by
  have := lt128 lo; have := wv_in x
  omega
theorem gap {a b : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 2 ^ 209) (b0 : 0 ≤ b) (b1 : b ≤ 2 ^ 209) : |a - b| < 2 ^ 255 := by rw [abs_lt]; omega
theorem fits {a t r : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 2 ^ 104) (r0 : 0 ≤ r) (r1 : r ≤ 2 ^ 104) (t0 : 0 ≤ t) (t1 : t < 2 ^ 120) : |a * r + t| < 2 ^ 255 := by
  have b0 := mul_nonneg a0 r0
  have b1 : a * r ≤ 2 ^ 208 := (mul_le_mul a1 r1 r0 (by positivity)).trans (by norm_num)
  rw [abs_lt]; omega
theorem ring_spec (x y : I128) (hx : |x.val| ≤ 2 ^ 104) (hy : |y.val| ≤ 2 ^ 104) :
    latent.direction.ring x y ⦃ s b => wv s = x.val ^ 2 + y.val ^ 2 ∧ (b = true ↔ InRing (x.val, y.val)) ⦄ := by
  have sq' (z : ℤ) (h : |z| ≤ 2 ^ 104) : 0 ≤ z * z ∧ z * z ≤ 2 ^ 208 :=
    ⟨mul_self_nonneg z, by rw [← abs_mul_abs_self]; exact (mul_le_mul h h (abs_nonneg _) (by positivity)).trans (by norm_num)⟩
  obtain ⟨x0, x1⟩ := sq' _ hx
  obtain ⟨y0, y1⟩ := sq' _ hy
  have sz : I128.size = 2 ^ 128 := by simp [I128.size, I128.numBits]
  unfold latent.direction.ring
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with plus_spec a b (by rw [abs_lt]; omega) as ⟨s, hs⟩
  have s0 : 0 ≤ wv s := by omega
  have s1 : wv s ≤ 2 ^ 209 := by omega
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ 98 := by rw [hi, sz]; decide +kernel
  step as ⟨i1, h1⟩
  step as ⟨c, hc⟩
  step with up_spec c 106#u32 (by decide) (by rw [hc, h1, vi]; decide +kernel) as ⟨lo, hl⟩
  step as ⟨j, hj⟩
  have vj : j.val = 2 ^ 102 := by rw [hj, sz]; decide +kernel
  step as ⟨j1, h2⟩
  step as ⟨d, hd⟩
  step with up_spec d 106#u32 (by decide) (by rw [hd, h2, vj]; decide +kernel) as ⟨up, hu⟩
  have vl : wv lo = 2 ^ 204 + 2 ^ 106 := by rw [hl, hc, h1, vi]; decide +kernel
  have vu : wv up = 2 ^ 208 - 2 ^ 106 := by rw [hu, hd, h2, vj]; decide +kernel
  step with minus_spec s lo (gap s0 s1 (by rw [vl]; norm_num) (by rw [vl]; norm_num)) as ⟨p, hp⟩
  step as ⟨p1, p2, ep⟩
  step with minus_spec up s (gap (by rw [vu]; norm_num) (by rw [vu]; norm_num) s0 s1) as ⟨q, hq⟩
  step as ⟨q1, q2, eq⟩
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  step as ⟨t, ht⟩
  have t0 : t = 0#u128 ↔ p1.val < 2 ^ 127 ∧ q1.val < 2 ^ 127 := by
    rw [UScalar.eq_equiv, ht, ho, UScalar.val_or, Nat.shiftRight_or_distrib, show (0#u128).val = 0 from rfl, Nat.or_eq_zero_iff,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), Nat.div_eq_zero_iff_lt (by positivity)]
  refine ⟨by rw [hs, ha, hb, sq, sq], ?_⟩
  rw [decide_eq_true_iff, t0, sign_bit ep, sign_bit eq, InRing, sq, sq, hp, hq, vl, vu, sub_nonneg, sub_nonneg, hs, ha, hb]
theorem neg128 (x : I128) (h : -2 ^ 127 < x.val) : core.num.I128.wrapping_neg x ⦃ r => r.val = -x.val ⦄ := by
  have := in128 x
  refine (spec_ok _).2 ?_
  show (-x.bv).toInt = _
  rw [BitVec.toInt_neg]
  exact bmod_of (k := 127) rfl (by omega) (by omega)
/-- The dividend of a coordinate c. -/
def size (c r n : ℤ) : ℤ := |c| * r + if c < 0 then n - 1 else 0
theorem size_div (c r n : ℤ) (hn : 0 < n) : (if c < 0 then -(size c r n / n) else size c r n / n) = c * r / n := by
  unfold size
  split_ifs with h
  · have a := Int.mul_ediv_add_emod (c * r) n
    have := Int.emod_nonneg (c * r) hn.ne'
    have := Int.emod_lt_of_pos (c * r) hn
    rw [abs_of_neg h, neg_eq_iff_eq_neg]
    exact ((Int.ediv_emod_unique (r := n - 1 - c * r % n) hn).2 ⟨by linear_combination -a, by omega, by omega⟩).1
  · rw [abs_of_nonneg (by omega), add_zero]
variable {pts : Std.Array (Std.Array I128 2#usize) 129#usize} {j : Usize} (hj : j.val < 129) {c : ℕ → ℤ}
  (hc : ∀ l < 2, ((pts.val[j.val]!).val[l]!).val = c l ∧ |c l| ≤ 2 ^ 104)
include hj hc in
theorem sizes_loop (r n : U128) (hr : r.val < 2 ^ 104) (n0 : 0 < n.val) (n1 : n.val < 2 ^ 120) (a b) :
    of_coins_loop0_loop0 ⟨0#usize, 2#usize⟩ pts j r n a b ⦃ a' b' => ∀ l < 2,
      wv a'.val[l]! = size (c l) r.val n.val ∧ (b'.val[l]!).val = if c l < 0 then 2 ^ 64 - 1 else 0 ⦄ := by
  unfold of_coins_loop0_loop0
  refine index_loop _ (fun k (s : Std.Array wide.Wide 2#usize × Std.Array U64 2#usize) => ∀ l < k,
    wv s.1.val[l]! = size (c l) r.val n.val ∧ (s.2.val[l]!).val = if c l < 0 then 2 ^ 64 - 1 else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨a, b⟩ hl e h
    have hl : l.val < 2 := by simpa using hl
    obtain ⟨c1, c2⟩ := hc l.val hl
    obtain ⟨c3, c4⟩ := abs_le.1 c2
    simp only [of_coins_loop0_loop0.body, e, lift, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨x, ex⟩
    have vx : x.val = c l.val := by rw [ex, ep, bang, bang, c1]
    step as ⟨m, em⟩
    step as ⟨b', eb⟩
    step as ⟨m1, em1⟩
    have g : b'.val[l.val]! = m := by rw [eb, Array.set_val_eq, get_set _ _ _ _ (by simpa using hl), if_pos rfl]
    rw [bang, g] at em1
    step as ⟨p1, ep1⟩
    step as ⟨x1, ex1⟩
    have vx1 : x1.val = c l.val := by rw [ex1, ep1, bang, bang, c1]
    step with neg128 x1 (by omega) as ⟨y, ey⟩
    step as ⟨p2, ep2⟩
    step as ⟨x2, ex2⟩
    have vx2 : x2.val = c l.val := by rw [ex2, ep2, bang, bang, c1]
    step with pick_spec m1 y x2 _ (em1 ▸ em) as ⟨z, ez⟩
    step as ⟨w, ew⟩
    step as ⟨m2, em2⟩
    rw [bang, g] at em2
    step with pick_spec m2 _ 0#i128 _ (em2 ▸ em) as ⟨t, et⟩
    step as ⟨w1, ew1⟩
    have vz : z.val = |c l.val| := by
      rw [ez]; split_ifs with d
      · rw [ey, vx1, abs_of_neg (vx ▸ d)]
      · rw [vx2, abs_of_nonneg (by omega)]
    have vt : t.val = if c l.val < 0 then (n.val : ℤ) - 1 else 0 := by
      rw [et, vx]; split_ifs
      · rw [s128]; exact bmod_of (k := 127) (by rw [wsub128, show (1#u128).val = 1 from rfl]; omega) (by omega) (by omega)
      · rfl
    rw [vz, s128, bmod_of (k := 127) rfl (by omega) (by omega)] at ew
    step with plus_spec w w1 (by
      rw [ew, ew1, vt]
      exact fits (abs_nonneg _) c2 (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)) as ⟨w2, ew2⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    dsimp only
    rw [ea, eb, Array.set_val_eq, Array.set_val_eq, get_set _ _ _ _ (by simpa using hl), get_set _ _ _ _ (by simpa using hl)]
    split_ifs with d
    · rw [d, ew2, ew, ew1, vt, em, vx]; exact ⟨rfl, by rw [if_pos (d ▸ ‹_›)]⟩
    · rw [d, ew2, ew, ew1, vt, em, vx]; exact ⟨rfl, by rw [if_neg (d ▸ ‹_›)]⟩
    · simpa only [if_pos ‹c i < 0›] using h i (by omega)
    · simpa only [if_neg ‹¬ c i < 0›] using h i (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [of_coins_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
include hj in
theorem put_loop (z : Zs) (b : Std.Array U64 2#usize) (q : Std.Array U128 2#usize) (hb : ∀ l < 2, (b.val[l]!).val = if c l < 0 then 2 ^ 64 - 1 else 0)
    (hq : ∀ l < 2, (q.val[l]!).val < 2 ^ 127) : of_coins_loop0_loop1 ⟨0#usize, 2#usize⟩ z j b q ⦃ z' => ∀ i, (z'.val.val[i]!).val =
      if i / 2 = j.val then (if c (i % 2) < 0 then -((q.val[i % 2]!).val : ℤ) else (q.val[i % 2]!).val) else (z.val.val[i]!).val ⦄ := by
  unfold of_coins_loop0_loop1
  refine index_loop _ (fun k (s : Zs) => ∀ i, (s.val.val[i]!).val = if i / 2 = j.val ∧ i % 2 < k then
    (if c (i % 2) < 0 then -((q.val[i % 2]!).val : ℤ) else (q.val[i % 2]!).val) else (z.val.val[i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' s hl e h
    have hl : l.val < 2 := by simpa using hl
    have := hq l.val hl
    simp only [of_coins_loop0_loop1.body, e, lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨m, em⟩
    step as ⟨x, ex⟩
    rw [bang] at em ex
    have vx : (UScalar.hcast .I128 x).val = (q.val[l.val]!).val := by rw [s128, ex]; exact bmod_of (k := 127) rfl (by omega) (by omega)
    step with neg128 _ (by omega : -2 ^ 127 < (UScalar.hcast .I128 x).val) as ⟨y, ey⟩
    step as ⟨x', ex'⟩
    rw [bang, ← ex] at ex'
    step with pick_spec m y _ _ (em ▸ hb l.val hl) as ⟨v, ev⟩
    step as ⟨a, ea⟩
    step as ⟨k, ek⟩
    step as ⟨o, eo⟩
    refine ⟨_, rfl, fun i => ?_⟩
    rw [eo, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    by_cases d : i = k.val
    · rw [if_pos d, if_pos (by omega), show i % 2 = l.val by omega, ev]
      split_ifs
      · rw [ey, vx]
      · rw [ex', vx]
    · rw [if_neg d, h i]; exact if_congr (by omega) rfl rfl
  · intro it it' s e h
    simp only [of_coins_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i => (h i).trans (if_congr (by simp; omega) rfl rfl)⟩
/-- The code holds the sorted values and the points of w. -/
structure Holds (s : Std.Array Long 128#usize) (p : Std.Array (Std.Array I128 2#usize) 129#usize) (w : Squares.Words) : Prop where
  kept : w.Kept
  sorted : ∀ j : Fin 128, (low (s.val[j.val]!).val 3 : ℤ) = w.s j.castSucc.succ
  points : ∀ j : Fin 129, ((p.val[j.val]!).val[0]!).val = w.x j ∧ ((p.val[j.val]!).val[1]!).val = w.y j
theorem coord_le {x y : ℤ} (h : x ^ 2 + y ^ 2 ≤ 2 ^ 208 - 2 ^ 106) : |x| ≤ isqrt (x ^ 2 + y ^ 2) ∧ isqrt (x ^ 2 + y ^ 2) < 2 ^ 104 :=
  ⟨le_isqrt (by rw [sq_abs]; nlinarith [sq_nonneg y]), isqrt_lt (by positivity) (by norm_num) (by omega)⟩
theorem size_lt {c r m : ℤ} (hc : |c| ≤ m) (m0 : 0 < m) (r0 : 0 ≤ r) (r1 : r < 2 ^ 96) :
    0 ≤ size c r (m * 2 ^ 16) ∧ size c r (m * 2 ^ 16) < m * 2 ^ 16 * 2 ^ 81 := by
  have a := mul_nonneg (abs_nonneg c) r0
  have b : |c| * r ≤ m * 2 ^ 96 := mul_le_mul hc r1.le r0 m0.le
  unfold size
  split_ifs <;> omega
end Fx

end Refine.Pingo
