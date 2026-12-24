import Refine.Pingo.Proof.Draws.Long
/-! # Integers of 256 bits: shifts down, and division by public numbers -/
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
namespace Dr
open wide Rust.Scalar Wd
open Refine.Pingo.Fd (low low_four lt64 c64 c128 bang)

theorem down_math {A x0 x1 x2 R P Q B : ℕ} (hA : A < B) (e : P * Q = 2 ^ 64) :
    (A + B * (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + R * 2 ^ 192)) / (B * P) % 2 ^ 128 =
      (x0 / P + x1 % P * Q + (x1 / P + x2 % P * Q) * 2 ^ 64) % 2 ^ 128 := by
  have p : 0 < P := Nat.pos_of_ne_zero fun h => by simp [h] at e
  have s (x : ℕ) : x * Q = x / P * 2 ^ 64 + x % P * Q := by
    conv_lhs => rw [← Nat.div_add_mod x P]
    rw [← e]; ring
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hA, Nat.zero_add,
    show x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + R * 2 ^ 192 = x0 + P * (x1 * Q + x2 * Q * 2 ^ 64 + R * Q * 2 ^ 128) by
      rw [show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, show 2 ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 by norm_num, ← e]; ring,
    Nat.add_mul_div_left _ _ p, s x1, s x2]
  generalize R * Q = y
  omega
theorem top_neg (x : U64) : (UScalar.hcast .I64 x).val < 0 ↔ 2 ^ 63 ≤ x.val := by
  have := lt64 x
  rw [s64, Int.bmod_def]; split <;> omega
theorem sign_math {U L X m W : ℤ} (e : U = L + X * 2 ^ 192) (l0 : 0 ≤ L) (l1 : L < 2 ^ 192) (hW : W % 2 ^ 256 = U)
    (w : -2 ^ 255 ≤ W ∧ W < 2 ^ 255) (hm : m = if 2 ^ 63 ≤ X then 2 ^ 64 - 1 else 0) : U + m * 2 ^ 256 = W + if W < 0 then 2 ^ 320 else 0 := by
  split_ifs at hm ⊢ <;> omega
theorem down_end {V W S P : ℤ} (hP : 0 < P) (h : V % 2 ^ 128 = (W + P * (2 ^ 128 * S)) / P % 2 ^ 128) : V % 2 ^ 128 = W / P % 2 ^ 128 := by
  rw [h, Int.add_mul_ediv_left _ _ hP.ne', Int.add_mul_emod_self_left]
theorem sign_word (a : Wide) {x0 x1 x2 x3 m : U64} (n : ℕ) (h2 : n ≤ 191)
    (ea : un a = x0.val + x1.val * 2 ^ 64 + x2.val * 2 ^ 128 + x3.val * 2 ^ 192)
    (ms : m.val = if (UScalar.hcast .I64 x3).val < 0 then 2 ^ 64 - 1 else 0) :
    ((un a + m.val * 2 ^ 256 : ℕ) : ℤ) = wv a + 2 ^ n * (2 ^ 128 * if wv a < 0 then 2 ^ (192 - n) else 0) := by
  have p : (2 : ℤ) ^ n * (2 ^ 128 * 2 ^ (192 - n)) = 2 ^ 320 := by rw [← pow_add, ← pow_add]; congr 1; omega
  have l0 := lt64 x0; have l1 := lt64 x1; have l2 := lt64 x2
  have t := top_neg x3
  have e := sign_math (U := un a) (L := x0.val + x1.val * 2 ^ 64 + x2.val * 2 ^ 128) (X := x3.val) (m := m.val) (by omega)
    (by omega) (by omega) (wv_mod a) (wv_in a) (by split_ifs at ms ⊢ <;> omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e]
  split_ifs
  · rw [p]
  · rw [mul_zero, mul_zero]
@[step] theorem down_spec (a : Wide) (n : U32) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 191) (h : |wv a / 2 ^ n.val| < 2 ^ 127) :
    Wide.down a n ⦃ r => r.val = wv a / 2 ^ n.val ⦄ := by
  unfold Wide.down Wide.down_loop
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  generalize hw : UScalar.cast .Usize i = w
  have vw : w.val = n.val / 64 := by rw [← hw, ← hi]; simp
  step as ⟨x3, h3⟩
  step as ⟨s, hs⟩
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3', e3⟩
  obtain rfl : x3' = x3 := e3.trans h3.symm
  have ms := (mask_of_sign (hs.trans (shr_sign _ rfl)) .U64).val
  generalize IScalar.hcast .U64 s = m at ms ⊢
  have ea : un a = x0.val + x1.val * 2 ^ 64 + x2.val * 2 ^ 128 + x3'.val * 2 ^ 192 := by
    rw [un, low_four, e0, e1, e2, e3, bang, bang, bang, bang]
  generalize hL : Array.make 5#usize [x0, x1, x2, x3', m] = L
  let A (j : ℕ) := (L.val[j]!).val
  let W (j : ℕ) := A (w.val + j) / 2 ^ b.val + A (w.val + j + 1) % 2 ^ b.val * 2 ^ (64 - b.val)
  refine spec_bind (Pₘ := fun r : Std.Array U64 2#usize => ∀ j < 2, (r.val[j]!).val = W j) ?_ fun r hr => ?_
  · refine index_loop _ (fun k (o : Std.Array U64 2#usize) => ∀ j < k, (o.val[j]!).val = W j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' o h2 e h3
      have h2 : k.val < 2 := by simpa using h2
      have fin (v : U64) (hv : v.val = W k.val) : ∀ j < k.val + 1, ((o.val.set k.val v)[j]!).val = W j := fun j hj => by
        by_cases c : j = k.val
        · rw [c, Fd.set_eq _ _ (by simpa using h2), hv]
        · rw [Fd.set_ne _ _ c, h3 j (by omega)]
      simp only [Wide.down_loop.body, e, lift, bind_tc_ok]
      step as ⟨d, hd⟩
      step as ⟨x, hx⟩
      step as ⟨_, back, _, hk⟩
      step as ⟨y, hy⟩
      rw [bang] at hx
      rw [Nat.shiftRight_eq_div_pow, hx, hd] at hy
      split
      · step as ⟨d1, hd1⟩
        step as ⟨d2, hd2⟩
        step as ⟨z, hz⟩
        step as ⟨c, hc⟩
        step as ⟨u, hu⟩
        step as ⟨y', hy'⟩
        step as ⟨o', ho⟩
        refine ⟨_, rfl, ?_⟩
        rw [bang] at hz hy'
        rw [hk, Array.set_val_eq, Fd.set_eq _ _ (by simpa using h2)] at hy'
        rw [ho, hk, Array.set_val_eq, Array.set_val_eq, List.set_set]
        refine fin _ ?_
        rw [Nat.shiftLeft_eq, size64, split (by omega), hc, show 64 - (64 - b.val) = b.val by omega, hz, hd2, hd1] at hu
        have := high_lt (b := 64 - b.val) (by omega) (lt64 (L.val[w.val + k.val]!))
        rw [show 64 - (64 - b.val) = b.val by omega] at this
        rw [hy', or_high (k := 64 - b.val) (by rw [hy]; exact this) hu, hy]
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hk, Array.set_val_eq]
        refine fin _ ?_
        have : b.val = 0 := by scalar_tac
        simp only [W, A, hy, this, pow_zero, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
    · intro it it' o e h3
      simp only [Wide.down_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h3⟩
  · step as ⟨o1, g1⟩
    step as ⟨j, hj⟩
    step as ⟨o0, g0⟩
    rw [s128, join _ _ _ hj, g1, g0, bang, bang, hr 0 (by omega), hr 1 (by omega)]
    refine bmod_of (k := 127) ?_ (abs_lt.1 h).1.le (abs_lt.1 h).2
    have pq : 2 ^ b.val * 2 ^ (64 - b.val) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
    have l0 := lt64 x0; have l1 := lt64 x1; have l2 := lt64 x2; have l3 := lt64 x3'
    have key : (W 1 * 2 ^ 64 + W 0) % 2 ^ 128 = (un a + m.val * 2 ^ 256) / 2 ^ n.val % 2 ^ 128 := by
      rw [show 2 ^ n.val = 2 ^ (64 * w.val) * 2 ^ b.val by rw [← pow_add]; congr 1; omega, Nat.add_comm, ea]
      have a0 : A 0 = x0.val := by simp only [A, ← hL]; rfl
      have a1 : A 1 = x1.val := by simp only [A, ← hL]; rfl
      have a2 : A 2 = x2.val := by simp only [A, ← hL]; rfl
      have a3 : A 3 = x3'.val := by simp only [A, ← hL]; rfl
      have a4 : A 4 = m.val := by simp only [A, ← hL]; rfl
      obtain c | c | c : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
      all_goals simp only [W, c, Nat.reduceAdd, a0, a1, a2, a3, a4]
      · rw [← down_math (A := 0) (B := 2 ^ (64 * 0)) (R := x3'.val + m.val * 2 ^ 64) (by norm_num) pq]; congr 2; ring
      · rw [← down_math (A := x0.val) (B := 2 ^ (64 * 1)) (R := m.val) l0 pq]; congr 2; ring
      · rw [← down_math (A := x0.val + x1.val * 2 ^ 64) (B := 2 ^ (64 * 2)) (R := 0) (by omega) pq]; congr 2; ring
    have sg := sign_word a n.val h2 ea ms
    have := congrArg (Nat.cast : ℕ → ℤ) key
    rw [Int.natCast_mod, Int.natCast_mod, Int.natCast_div, sg, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    exact down_end (by positivity) this
/-- x holds the divisor d, with its inverse and its lift. -/
def Divides (x : Divisor) (d : ℤ) : Prop := 2 ≤ d ∧ d ≤ 2 ^ 62 ∧ x.d.val = d ∧ x.inverse.val = (2 ^ 128 - 1) / d ∧ x.lift.val = 2 ^ 124 / d + 1
@[step] theorem divisor_spec (d : U64) (h1 : 2 ≤ d.val) (h2 : d.val ≤ 2 ^ 62) : Divisor.new d ⦃ r => Divides r d.val ⦄ := by
  unfold Divisor.new
  step
  step as ⟨i, hi⟩
  rw [size64] at hi
  step
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨j, hj⟩
  rw [size128] at hj
  step as ⟨b, hb⟩
  have vj : j.val = 2 ^ 124 := by rw [hj]; norm_num [Nat.shiftLeft_eq]
  have : b.val ≤ 2 ^ 124 := by rw [hb, vj]; exact Nat.div_le_self _ _
  have := Fd.max128
  step as ⟨c, hc⟩
  have mx : U128.rMax = 2 ^ 128 - 1 := rfl
  rw [c128] at ha hb
  refine ⟨by omega, by omega, by simp, ?_, ?_⟩
  · rw [ha, mx]; push_cast; rfl
  · rw [hc, hb, vj]; push_cast; rfl
/-- The estimate of the quotient is short by at most one. -/
theorem estimate {u d m q l : ℤ} (d0 : 2 ≤ d) (d1 : d ≤ 2 ^ 62) (u0 : 0 ≤ u) (u1 : u < 2 ^ 126) (hm : m = (2 ^ 128 - 1) / d)
    (e : q * 2 ^ 128 + l = u * m) (l0 : 0 ≤ l) (l1 : l < 2 ^ 128) : q * d ≤ u ∧ u < q * d + 2 * d := by
  have m1 : m * d ≤ 2 ^ 128 - 1 := hm ▸ Int.ediv_mul_le _ (by omega)
  have m2 : 2 ^ 128 - 1 < m * d + d := by
    have := Int.lt_ediv_add_one_mul_self (2 ^ 128 - 1) (show 0 < d by omega); rw [← hm] at this; linarith
  have f : (q * d) * 2 ^ 128 + l * d = u * (m * d) := by rw [← mul_assoc, ← e]; ring
  have g1 : u * (m * d) ≤ u * (2 ^ 128 - 1) := mul_le_mul_of_nonneg_left m1 u0
  have g2 : u * (2 ^ 128 - d) ≤ u * (m * d) := mul_le_mul_of_nonneg_left (by omega) u0
  have g3 : 0 ≤ l * d := mul_nonneg l0 (by omega)
  have g4 : l * d ≤ 2 ^ 128 * d := mul_le_mul_of_nonneg_right l1.le (by omega)
  have g5 : u * d ≤ 2 ^ 126 * d := mul_le_mul_of_nonneg_right u1.le (by omega)
  rw [mul_sub] at g1 g2
  generalize q * d = a, l * d = b, u * (m * d) = c, u * d = s at *
  omega
theorem divide_spec {x d} (h : Divides x d) (v : I128) (hv : |v.val| < 2 ^ 124) :
    Divisor.divide x v ⦃ q r => q.val = v.val / d ∧ r.val = v.val % d ⦄ := by
  obtain ⟨d0, d1, hd, hm, hl⟩ := h
  obtain ⟨v0, v1⟩ := abs_lt.1 hv
  have t1 : (2 ^ 124 / d) * d ≤ 2 ^ 124 := Int.ediv_mul_le _ (by omega)
  have t2 := Int.lt_ediv_add_one_mul_self (2 ^ 124) (show 0 < d by omega)
  have t3 : 2 ^ 124 / d ≤ 2 ^ 124 := Int.ediv_le_self _ (by norm_num)
  rw [← hl] at t2
  have t4 : (x.lift.val : ℤ) * d ≤ 2 ^ 124 + d := by rw [hl]; linarith
  unfold Divisor.divide
  simp only [lift, bind_tc_ok]
  generalize hu : core.num.U128.wrapping_add (IScalar.hcast .U128 v) (core.num.U128.wrapping_mul x.lift x.d) = u
  have vu : (u.val : ℤ) = v.val + x.lift.val * d := by rw [← hu, wadd128, wmul128, h128, hd]; omega
  step as ⟨q, l, e⟩
  obtain ⟨q0, q1⟩ := estimate d0 d1 (u := u.val) (q := q.val) (l := l.val) (by positivity) (by omega) hm (by exact_mod_cast e) (by positivity)
    (by exact_mod_cast Glaze.Fx.lt128 l)
  have q2 : (0 : ℤ) ≤ q.val * d := mul_nonneg (by positivity) (by omega)
  generalize hr : UScalar.cast .U64 (core.num.U128.wrapping_sub u (core.num.U128.wrapping_mul q x.d)) = r
  have vr : (r.val : ℤ) = u.val - q.val * d := by
    rw [← hr, c64]; push_cast; rw [wsub128, wmul128, hd]; omega
  generalize hD : UScalar.cast .U64 x.d = D
  have vD : (D.val : ℤ) = d := by rw [← hD, c64]; omega
  step as ⟨s, hs⟩
  step as ⟨k, hk⟩
  have lt : (UScalar.hcast .I64 (core.num.U64.wrapping_sub r D)).val < 0 ↔ (r.val : ℤ) < d := by
    rw [s64, wsub64, vD, Int.bmod_def]; split <;> omega
  have mk := ((mask_of_sign (hs.trans (shr_sign _ rfl)) .U64).congr lt).not
  rw [← hk] at mk
  have m1 := mk.and_left 1#u64
  have m2 := mk.and_left D
  have key : ∀ c r' : ℤ, 0 ≤ r' → r' < d → v.val = c * d + r' → v.val / d = c ∧ v.val % d = r' := fun c r' a b e =>
    (Int.ediv_emod_unique (by omega)).2 ⟨by rw [e]; ring, a, b⟩
  have bq : -2 ^ 124 ≤ v.val / d ∧ v.val / d ≤ 2 ^ 124 := by
    constructor
    · exact Int.le_ediv_of_mul_le (by omega) (by nlinarith)
    · exact Int.ediv_le_of_le_mul (by omega) (by nlinarith)
  rw [s128, s128, wsub128, wadd128, wsub64, c128, m1, m2]
  by_cases c : (r.val : ℤ) < d
  · obtain ⟨k1, k2⟩ := key (q.val - x.lift.val) r.val (by positivity) c (by rw [vr, vu]; ring)
    rw [if_neg (not_not.2 c), if_neg (not_not.2 c), k2]
    exact ⟨bmod_of (k := 127) (by rw [k1]; push_cast; omega) (by omega) (by omega), bmod_of (k := 127) (by push_cast; omega) (by omega) (by omega)⟩
  · obtain ⟨k1, k2⟩ := key (q.val + 1 - x.lift.val) (r.val - d) (by omega) (by omega) (by rw [vr, vu]; ring)
    rw [if_pos c, if_pos c, k2, vD, show (1#u64).val = 1 from rfl]
    exact ⟨bmod_of (k := 127) (by rw [k1]; push_cast; omega) (by omega) (by omega), bmod_of (k := 127) (by omega) (by omega) (by omega)⟩
end Dr

end Refine.Pingo
