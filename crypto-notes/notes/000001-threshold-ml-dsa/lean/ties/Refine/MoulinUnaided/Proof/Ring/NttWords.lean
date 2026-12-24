import Refine.MoulinUnaided.Proof.Ring.Nega
import Refine.MoulinUnaided.Proof.Ring.Prime
/-! # src/ring/ntt.rs: steps on single words -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.ntt Rust.Scalar

theorem size64 : UScalar.size .U64 = 18446744073709551616 := by rw [Rust.Scalar.size_eq]; rfl
theorem wadd (a b : U64) (h : a.val + b.val < 2 ^ 64) : (core.num.U64.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64]; omega
theorem wsub (a b : U64) (h : b.val ≤ a.val) : (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  have : a.val < 2 ^ 64 := by scalar_tac
  rw [core.num.U64.wrapping_sub_val_eq, size64]; omega

theorem less_eq (x m : U64) (h : x.val < m.val + 2 ^ 63 ∧ m.val ≤ x.val + 2 ^ 63) :
    less x m ⦃ r => r.val = if x.val < m.val then x.val else x.val - m.val ⦄ := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hm : m.val < 2 ^ 64 := by scalar_tac
  unfold less
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  have hy := core.num.U64.wrapping_sub_val_eq x m
  rw [size64] at hy
  have sign : s.val = if x.val < m.val then -1 else 0 := by
    rw [hs, shr_sign _ (k := 63) rfl, UScalar.hcast_val_eq, hy]
    have e : (2 ^ IScalarTy.I64.numBits : ℕ) = 18446744073709551616 := rfl
    simp only [e, Int.bmod]
    split_ifs <;> omega
  have := (mask_of_sign sign .U64).and_right m
  rw [core.num.U64.wrapping_add_val_eq, size64, this, hy]
  split_ifs <;> omega
theorem high_spec (a b : U64) : high a b ⦃ r => r.val = a.val * b.val / 2 ^ 64 ⦄ := by
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hab : a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  unfold high
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  have e : s.val = a.val * b.val / 2 ^ 64 := by
    rw [hs, core.num.U128.wrapping_mul_val_eq, Nat.shiftRight_eq_div_pow]
    simp only [UScalar.cast_val_eq, UScalar.size, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show a.val < _ by omega), Nat.mod_eq_of_lt (show b.val < _ by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, e]
  omega
theorem quotient_spec (w p : U64) (h : w.val < p.val) : quotient w p ⦃ r => r.val = w.val * 2 ^ 64 / p.val ⦄ := by
  have hw : w.val < 2 ^ 64 := by scalar_tac
  have hp : p.val < 2 ^ 64 := by scalar_tac
  have lt : w.val * 2 ^ 64 / p.val < 2 ^ 64 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right h (by norm_num))
  have cw : (UScalar.cast .U128 w).val = w.val := by scalar_tac
  have cp : (UScalar.cast .U128 p).val = p.val := by scalar_tac
  unfold quotient
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  step as ⟨t, ht⟩
  have e : s.val = w.val * 2 ^ 64 := by
    rw [hs, cw, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; simp; omega)
  rw [UScalar.cast_val_eq, ht, e, cp]
  exact Nat.mod_eq_of_lt lt
theorem shoup {a w p : ℕ} (ha : a < 2 ^ 64) (hp : 0 < p) :
    a * (w * 2 ^ 64 / p) / 2 ^ 64 * p ≤ a * w ∧ a * w < a * (w * 2 ^ 64 / p) / 2 ^ 64 * p + 2 * p := by
  generalize hq : w * 2 ^ 64 / p = q
  generalize hh : a * q / 2 ^ 64 = h
  have q1 : q * p ≤ w * 2 ^ 64 := hq ▸ Nat.div_mul_le_self _ _
  have q2 : w * 2 ^ 64 < q * p + p := by rw [← hq]; exact Nat.lt_div_mul_add hp
  have h1 : h * 2 ^ 64 ≤ a * q := hh ▸ Nat.div_mul_le_self _ _
  have h2 : a * q < h * 2 ^ 64 + 2 ^ 64 := by rw [← hh]; exact Nat.lt_div_mul_add (by norm_num)
  constructor
  · refine Nat.le_of_mul_le_mul_right (c := 2 ^ 64) ?_ (by norm_num)
    nlinarith [Nat.mul_le_mul_right p h1, Nat.mul_le_mul_left a q1]
  · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ 64) ?_
    nlinarith [Nat.mul_le_mul_right p h2.le, Nat.mul_le_mul_left a q2.le, Nat.mul_lt_mul_of_pos_right ha hp]

/-- The word u lies below b and holds x modulo p. -/
def Near' (p b : ℕ) (u : U64) (x : ZMod p) : Prop := u.val < b ∧ (u.val : ZMod p) = x
/-- The words w and q hold the root r and its quotient. -/
def Root (p : ℕ) (w q : U64) (r : ZMod p) : Prop := w.val < p ∧ (w.val : ZMod p) = r ∧ q.val = w.val * 2 ^ 64 / p
variable {p : ℕ} {pw : U64} (hp : pw.val = p) (small : p < 2 ^ 61)
include hp small
theorem times_spec {a w q : U64} {x r : ZMod p} (ha : (a.val : ZMod p) = x) (hw : Root p w q r) :
    times a w q pw ⦃ t => Near' p (2 * p) t (x * r) ⦄ := by
  have lt : a.val < 2 ^ 64 := by scalar_tac
  obtain ⟨s1, s2⟩ := shoup (w := w.val) lt (show 0 < p by have := hw.1; omega)
  unfold times
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (high_spec a q) fun h hh => spec.ret ?_
  rw [hw.2.2] at hh
  have e : (core.num.U64.wrapping_sub (core.num.U64.wrapping_mul a w) (core.num.U64.wrapping_mul h pw)).val =
      a.val * w.val - h.val * p := by
    rw [← hh] at s1 s2
    rw [core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_mul_val_eq, core.num.U64.wrapping_mul_val_eq, size64, hp]
    omega
  rw [← hh] at s1 s2
  refine ⟨by omega, ?_⟩
  rw [e, Nat.cast_sub s1]
  simp [ha, hw.2.1]
/-- less takes a word below 2 c p to one below c p. -/
theorem less_near {c b : ℕ} {u m : U64} {x : ZMod p} (hu : Near' p b u x) (hm : m.val = c * p) (hc : c ≤ 4) (hb : b ≤ 2 * (c * p)) :
    less u m ⦃ r => Near' p (c * p) r x ⦄ := by
  have := Nat.mul_le_mul_right p hc
  have := hu.1
  refine spec_mono (less_eq u m (by omega)) fun r hr => ?_
  split_ifs at hr with h
  · exact ⟨by omega, hr ▸ hu.2⟩
  · refine ⟨by omega, ?_⟩
    rw [hr, Nat.cast_sub (by omega), hm, hu.2]; simp
theorem add_near {b b' : ℕ} {u v : U64} {x y : ZMod p} (hu : Near' p b u x) (hv : Near' p b' v y) (hb : b + b' ≤ 8 * p) :
    Near' p (b + b') (core.num.U64.wrapping_add u v) (x + y) := by
  have := hu.1; have := hv.1
  have e := wadd u v (by omega)
  exact ⟨by omega, by rw [e, Nat.cast_add, hu.2, hv.2]⟩
/-- u + c p - v. -/
theorem sub_near {c b : ℕ} {u v m : U64} {x y : ZMod p} (hu : Near' p b u x) (hv : Near' p (c * p) v y) (hm : m.val = c * p)
    (hb : b + c * p ≤ 8 * p) :
    Near' p (b + c * p) (core.num.U64.wrapping_sub (core.num.U64.wrapping_add u m) v) (x - y) := by
  have := hu.1; have := hv.1
  have e := wadd u m (by omega)
  have e' := wsub (core.num.U64.wrapping_add u m) v (by omega)
  refine ⟨by omega, ?_⟩
  rw [e', Nat.cast_sub (by omega), e, hm, Nat.cast_add, hu.2, hv.2]; simp
theorem mul_prime (c : U64) (hc : c.val ≤ 4) : c * pw ⦃ m => m.val = c.val * p ⦄ := by
  have := Nat.mul_le_mul_right p hc
  exact spec_mono (U64.mul_spec (by rw [hp]; scalar_tac)) fun _ h => hp ▸ h
omit hp small in
theorem Near'.mono {b b' : ℕ} {u : U64} {x y : ZMod p} (h : Near' p b u x) (hb : b ≤ b') (e : x = y := by rfl) : Near' p b' u y :=
  ⟨h.1.trans_le hb, e ▸ h.2⟩
theorem least_spec {u : U64} {x : ZMod p} (hu : Near' p (8 * p) u x) : least u pw ⦃ r => Near' p p r x ⦄ := by
  unfold least
  refine spec_bind (mul_prime hp small 4#u64 (by decide)) fun m4 h4 => ?_
  refine spec_bind (less_near hp small (c := 4) hu h4 (by omega) (by omega)) fun a ha => ?_
  refine spec_bind (mul_prime hp small 2#u64 (by decide)) fun m2 h2 => ?_
  refine spec_bind (less_near hp small (c := 2) ha h2 (by omega) (by omega)) fun a ha => ?_
  exact spec_mono (less_near hp small (c := 1) ha (by omega) (by omega) (by omega)) fun r hr => hr.mono (by omega)

/-! ## Butterflies on four words -/
/-- The six words hold three roots with their quotients. -/
def Roots (p : ℕ) (w : Array U64 6#usize) (r r₀ r₁ : ZMod p) : Prop :=
  ∃ a b c d e f, w.val = [a, b, c, d, e, f] ∧ Root p a b r ∧ Root p c d r₀ ∧ Root p e f r₁
/-- The four words lie below b and hold the four values. -/
def Four (p b : ℕ) (x : Array U64 4#usize) (x₀ x₁ x₂ x₃ : ZMod p) : Prop :=
  Near' p b x.val[0]! x₀ ∧ Near' p b x.val[1]! x₁ ∧ Near' p b x.val[2]! x₂ ∧ Near' p b x.val[3]! x₃
omit hp small in
theorem index_at {N : Usize} (x : Array U64 N) (i : Usize) (h : i.val < N.val := by decide) :
    Array.index_usize x i = ok x.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Array.index_usize_spec x i (by simpa using h))
  rw [e, hy, getElem!_pos]
theorem split_spec {x w} {r r₀ r₁ x₀ x₁ x₂ x₃ : ZMod p} (hx : Four p (8 * p) x x₀ x₁ x₂ x₃) (hw : Roots p w r r₀ r₁) :
    split x w pw ⦃ z => Four p (8 * p) z (x₀ + x₂ * r + (x₁ + x₃ * r) * r₀) (x₀ + x₂ * r - (x₁ + x₃ * r) * r₀)
      (x₀ - x₂ * r + (x₁ - x₃ * r) * r₁) (x₀ - x₂ * r - (x₁ - x₃ * r) * r₁) ⦄ := by
  obtain ⟨a, b, c, d, e, f, hl, ha, hc, he⟩ := hw
  obtain ⟨m4, e4, h4⟩ := spec_imp_exists (mul_prime hp small 4#u64 (by decide))
  obtain ⟨m2, e2, h2⟩ := spec_imp_exists (mul_prime hp small 2#u64 (by decide))
  unfold split
  simp only [index_at x 0#usize, index_at x 1#usize, index_at x 2#usize, index_at x 3#usize, index_at w 0#usize,
    index_at w 1#usize, index_at w 2#usize, index_at w 3#usize, index_at w 4#usize, index_at w 5#usize, e4, e2, hl,
    Std.lift, bind_tc_ok]
  refine spec_bind (less_near hp small (c := 4) hx.1 h4 (by omega) (by omega)) fun y0 g0 => ?_
  refine spec_bind (less_near hp small (c := 4) hx.2.1 h4 (by omega) (by omega)) fun y1 g1 => ?_
  refine spec_bind (times_spec hp small hx.2.2.1.2 ha) fun t2 g2 => ?_
  refine spec_bind (times_spec hp small hx.2.2.2.2 ha) fun t3 g3 => ?_
  have u0 := add_near hp small g0 g2 (by omega)
  have u2 := sub_near hp small (c := 2) g0 g2 h2 (by omega)
  refine spec_bind (times_spec hp small (add_near hp small g1 g3 (by omega)).2 hc) fun s1 k1 => ?_
  refine spec_bind (times_spec hp small (sub_near hp small (c := 2) g1 g3 h2 (by omega)).2 he) fun s3 k3 => spec.ret ?_
  exact ⟨(add_near hp small u0 k1 (by omega)).mono (by omega), (sub_near hp small (c := 2) u0 k1 h2 (by omega)).mono (by omega),
    (add_near hp small u2 k3 (by omega)).mono (by omega), (sub_near hp small (c := 2) u2 k3 h2 (by omega)).mono (by omega)⟩
theorem join_spec {x w} {r r₀ r₁ x₀ x₁ x₂ x₃ : ZMod p} (hx : Four p (2 * p) x x₀ x₁ x₂ x₃) (hw : Roots p w r r₀ r₁) :
    join x w pw ⦃ z => Four p (2 * p) z (x₀ + x₁ + (x₂ + x₃)) ((x₁ - x₀) * r₀ + (x₃ - x₂) * r₁)
      ((x₂ + x₃ - (x₀ + x₁)) * r) (((x₃ - x₂) * r₁ - (x₁ - x₀) * r₀) * r) ⦄ := by
  obtain ⟨a, b, c, d, e, f, hl, ha, hc, he⟩ := hw
  obtain ⟨m4, e4, h4⟩ := spec_imp_exists (mul_prime hp small 4#u64 (by decide))
  obtain ⟨m2, e2, h2⟩ := spec_imp_exists (mul_prime hp small 2#u64 (by decide))
  unfold join
  simp only [index_at x 0#usize, index_at x 1#usize, index_at x 2#usize, index_at x 3#usize, index_at w 0#usize,
    index_at w 1#usize, index_at w 2#usize, index_at w 3#usize, index_at w 4#usize, index_at w 5#usize, e4, e2, hl,
    Std.lift, bind_tc_ok]
  have y0 := add_near hp small hx.1 hx.2.1 (by omega)
  have y2 := add_near hp small hx.2.2.1 hx.2.2.2 (by omega)
  refine spec_bind (times_spec hp small (sub_near hp small (c := 2) hx.2.1 hx.1 h2 (by omega)).2 hc) fun y1 g1 => ?_
  refine spec_bind (times_spec hp small (sub_near hp small (c := 2) hx.2.2.2 hx.2.2.1 h2 (by omega)).2 he) fun y3 g3 => ?_
  refine spec_bind (less_near hp small (c := 4) (add_near hp small y0 y2 (by omega)) h4 (by omega) (by omega)) fun z g => ?_
  refine spec_bind (less_near hp small (c := 2) g h2 (by omega) (by omega)) fun z0 k0 => ?_
  refine spec_bind (less_near hp small (c := 2) (add_near hp small g1 g3 (by omega)) h2 (by omega) (by omega)) fun z1 k1 => ?_
  refine spec_bind (times_spec hp small (sub_near hp small (c := 4) y2 (y0.mono (by omega)) h4 (by omega)).2 ha) fun z2 k2 => ?_
  refine spec_bind (times_spec hp small (sub_near hp small (c := 2) g3 g1 h2 (by omega)).2 ha) fun z3 k3 => spec.ret ?_
  exact ⟨k0, k1, k2, k3⟩
end Refine.MoulinUnaided.Ring
