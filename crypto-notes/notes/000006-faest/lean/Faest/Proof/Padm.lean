import Faest.Proof.PadmChkA
import Faest.Proof.PadmChkB
import Faest.Proof.PadmChkC
import Faest.Proof.CSConv
/-! At least a `2^-20` fraction of last challenges is admissible, so signing essentially never fails. -/
namespace Faest
open Ctx

theorem Padm.of_chk {C : Ctx} (hP : ParamsOK C.P) (hL : 0 < C.P.L) {A d0 H : Nat} (hA : A ≤ C.P.tau)
    (hd : (d0 - 1) * C.P.tau ≤ C.P.Topen + 2 * C.P.tau - 1) (h : 2 ^ C.P.lam ≤ bound C.P A d0 H * 2 ^ 20) : 1 / 2 ^ 20 ≤ C.padm := by
  refine Rat.le_trans ?_ (bound_le hP hL hA d0 H hd)
  have h1 : ((2 : Rat) ^ C.P.lam) ≤ (bound C.P A d0 H : Rat) * 2 ^ 20 := by
    have := Rat.natCast_le_natCast.2 h
    rwa [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow] at this
  have hx : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by grind)
  generalize (2 : Rat) ^ C.P.lam = x at *
  generalize (bound C.P A d0 H : Rat) = y at *
  have := div_le_div_right' (c := x * 2 ^ 20) (by grind) h1
  have e1 : x / (x * 2 ^ 20) = 1 / 2 ^ 20 := by grind
  have e2 : y * 2 ^ 20 / (x * 2 ^ 20) = y / x := by grind
  rwa [e1, e2] at this

theorem padm_ge (s : ParamSet) (T b) : 1 / 2 ^ 20 ≤ (faest s T b).padm := by
  have hP : ParamsOK (faest s T b).P := s.paramsOK
  cases s with
  | f128s =>
    exact Padm.of_chk (C := faest .f128s T b) hP (by show 0 < ParamSet.f128s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.f128s.params.tau; decide)
      (by show (9 - 1) * ParamSet.f128s.params.tau ≤ ParamSet.f128s.params.Topen + 2 * ParamSet.f128s.params.tau - 1; decide)
      Padm.chk_f128s
  | f128f =>
    exact Padm.of_chk (C := faest .f128f T b) hP (by show 0 < ParamSet.f128f.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.f128f.params.tau; decide)
      (by show (7 - 1) * ParamSet.f128f.params.tau ≤ ParamSet.f128f.params.Topen + 2 * ParamSet.f128f.params.tau - 1; decide)
      Padm.chk_f128f
  | f192s =>
    exact Padm.of_chk (C := faest .f192s T b) hP (by show 0 < ParamSet.f192s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.f192s.params.tau; decide)
      (by show (10 - 1) * ParamSet.f192s.params.tau ≤ ParamSet.f192s.params.Topen + 2 * ParamSet.f192s.params.tau - 1; decide)
      Padm.chk_f192s
  | f192f =>
    exact Padm.of_chk (C := faest .f192f T b) hP (by show 0 < ParamSet.f192f.params.L; decide +kernel)
      (by show 16 ≤ ParamSet.f192f.params.tau; decide)
      (by show (8 - 1) * ParamSet.f192f.params.tau ≤ ParamSet.f192f.params.Topen + 2 * ParamSet.f192f.params.tau - 1; decide)
      Padm.chk_f192f
  | f256s =>
    exact Padm.of_chk (C := faest .f256s T b) hP (by show 0 < ParamSet.f256s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.f256s.params.tau; decide)
      (by show (10 - 1) * ParamSet.f256s.params.tau ≤ ParamSet.f256s.params.Topen + 2 * ParamSet.f256s.params.tau - 1; decide)
      Padm.chk_f256s
  | f256f =>
    exact Padm.of_chk (C := faest .f256f T b) hP (by show 0 < ParamSet.f256f.params.L; decide +kernel)
      (by show 17 ≤ ParamSet.f256f.params.tau; decide)
      (by show (8 - 1) * ParamSet.f256f.params.tau ≤ ParamSet.f256f.params.Topen + 2 * ParamSet.f256f.params.tau - 1; decide)
      Padm.chk_f256f
  | em128s =>
    exact Padm.of_chk (C := faest .em128s T b) hP (by show 0 < ParamSet.em128s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.em128s.params.tau; decide)
      (by show (9 - 1) * ParamSet.em128s.params.tau ≤ ParamSet.em128s.params.Topen + 2 * ParamSet.em128s.params.tau - 1; decide)
      Padm.chk_em128s
  | em128f =>
    exact Padm.of_chk (C := faest .em128f T b) hP (by show 0 < ParamSet.em128f.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.em128f.params.tau; decide)
      (by show (7 - 1) * ParamSet.em128f.params.tau ≤ ParamSet.em128f.params.Topen + 2 * ParamSet.em128f.params.tau - 1; decide)
      Padm.chk_em128f
  | em192s =>
    exact Padm.of_chk (C := faest .em192s T b) hP (by show 0 < ParamSet.em192s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.em192s.params.tau; decide)
      (by show (10 - 1) * ParamSet.em192s.params.tau ≤ ParamSet.em192s.params.Topen + 2 * ParamSet.em192s.params.tau - 1; decide)
      Padm.chk_em192s
  | em192f =>
    exact Padm.of_chk (C := faest .em192f T b) hP (by show 0 < ParamSet.em192f.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.em192f.params.tau; decide)
      (by show (8 - 1) * ParamSet.em192f.params.tau ≤ ParamSet.em192f.params.Topen + 2 * ParamSet.em192f.params.tau - 1; decide)
      Padm.chk_em192f
  | em256s =>
    exact Padm.of_chk (C := faest .em256s T b) hP (by show 0 < ParamSet.em256s.params.L; decide +kernel)
      (by show 0 ≤ ParamSet.em256s.params.tau; decide)
      (by show (9 - 1) * ParamSet.em256s.params.tau ≤ ParamSet.em256s.params.Topen + 2 * ParamSet.em256s.params.tau - 1; decide)
      Padm.chk_em256s
  | em256f =>
    exact Padm.of_chk (C := faest .em256f T b) hP (by show 0 < ParamSet.em256f.params.L; decide +kernel)
      (by show 17 ≤ ParamSet.em256f.params.tau; decide)
      (by show (8 - 1) * ParamSet.em256f.params.tau ≤ ParamSet.em256f.params.Topen + 2 * ParamSet.em256f.params.tau - 1; decide)
      Padm.chk_em256f

theorem one_sub_pow_le {p : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : Nat) : (1 - p) ^ n * (1 + n * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 0 ≤ (1 - p) ^ n := Rat.pow_nonneg (by grind)
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h2 := Rat.mul_nonneg hx (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) (show (0 : Rat) ≤ n + 1 by grind))
    rw [Rat.pow_succ, Rat.natCast_add]
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind

theorem pow_le_pow_of_le {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg h0))
      (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_trans h0 h))

theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem rat_pow_mul (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, rat_pow_add, ih, Rat.pow_succ]

theorem fail_le {p : Rat} (h0 : 1 / 2 ^ 20 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ (1 / 2) ^ 4096 := by
  have hp : 0 ≤ p := by grind
  have hc : ((2 ^ 20 : Nat) : Rat) = 1048576 := by decide +kernel
  have h4 : 0 ≤ 1048576 * p - 1 := by grind
  have h3 : 0 ≤ 1 - p := by grind
  have hx : 0 ≤ (1 - p) ^ 2 ^ 20 := Rat.pow_nonneg h3
  have h2 := one_sub_pow_le hp h1 (2 ^ 20)
  rw [show 2 ^ 32 = 2 ^ 20 * 4096 by decide, rat_pow_mul]
  refine pow_le_pow_of_le hx ?_ _
  rw [hc] at h2
  generalize (1 - p) ^ 2 ^ 20 = x at *
  have := Rat.mul_nonneg hx h4
  grind

theorem padm_pow_le (s : ParamSet) (T b) : (1 - (faest s T b).padm) ^ 2 ^ 32 ≤ (1 / 2) ^ 4096 :=
  fail_le (padm_ge s T b) (avg_le fun _ => ind_le_one _)

end Faest
