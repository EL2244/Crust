import GyreHelped.Engine.Proof.Circuit.Tables
import Gyre.Circuit.Proof.Small
import GyreHelped.Proof.AheadRounding
import GyreHelped.Proof.AheadBits
/-! # The algebra of one lane

The facts on values of `ℤ/q` that the circuit rests on in one lane. A bit's weight turns a nonzero `a` into 0 or 1 by its sign,
and a trit's weights turn it into 0, 1 or -1 by the cube root of one that it carries. The quadratic character is
multiplicative and 5 is a non-square, so the step after a character test turns the test's bit into the verdict that its form
is a square. The three forms, read from the bits of `R`, the bits of `u` and `D`, never vanish and decide `wrap` and the borrow,
so the circuit's digit is the model's. The rule that keeps the first candidates that pass keeps distinct ones that passed. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (value)
open scoped BigOperators

/-! ## Bits -/

theorem root_cases {a : Fq} (_ha : a ≠ 0) : Gyre.Circuit.root (a * a) = a ∨ Gyre.Circuit.root (a * a) = -a :=
  mul_self_eq_mul_self_iff.1 (Gyre.Circuit.root_sq ⟨a, rfl⟩)

theorem sqRoot_mul (a : Fq) : sqRoot (a * a) = Gyre.Circuit.root (a * a) := if_pos ⟨a, rfl⟩

theorem root_mul_ne {a : Fq} (ha : a ≠ 0) : Gyre.Circuit.root (a * a) ≠ 0 := Gyre.Circuit.root_ne (mul_ne_zero ha ha)

theorem ne_neg_self {a : Fq} (ha : a ≠ 0) : a ≠ -a := fun h =>
  mul_ne_zero Gyre.Circuit.two_ne ha (by linear_combination h)

/-- A bit's weight gives `w` if `a` is the root of its square, and 0 if it is the other root. -/
theorem bit_eval {a : Fq} (ha : a ≠ 0) (w : Fq) :
    w * 2⁻¹ * (Gyre.Circuit.root (a * a))⁻¹ * a + w * 2⁻¹ = if a = Gyre.Circuit.root (a * a) then w else 0 := by
  have h2 := Gyre.Circuit.two_ne
  rcases root_cases ha with h | h <;> rw [h]
  · rw [if_pos rfl]
    field_simp
    ring
  · rw [if_neg (ne_neg_self ha)]
    field_simp
    ring

/-! ## Trits -/

theorem omega_cube : Gyre.Circuit.ω ^ 3 = 1 := Gyre.Circuit.ω_cube
theorem omega_ne : Gyre.Circuit.ω ≠ 1 := by decide +kernel
theorem omega_sq_ne_one : Gyre.Circuit.ω ^ 2 ≠ 1 := by decide +kernel
theorem omega_sq_ne : Gyre.Circuit.ω ^ 2 ≠ Gyre.Circuit.ω := by decide +kernel
theorem omega_gap : Gyre.Circuit.ω - Gyre.Circuit.ω ^ 2 = sqrtMinus3 := by decide +kernel
theorem sqrtMinus3_ne : sqrtMinus3 ≠ 0 := Gyre.Circuit.divisor_ne

/-- The cube of the cube root that a helper takes is the opened cube. -/
theorem cubeRoot_cube {a : Fq} (ha : a ≠ 0) : cubeRoot (a * (a * a)) ^ 3 = a ^ 3 := by
  have h : ((a * (a * a)) ^ 1862315) ^ 3 = a ^ 3 := Gyre.Circuit.root_cube ha
  rw [cubeRoot, if_pos (h.trans (by ring)), h]
theorem cubeRoot_ne {a : Fq} (ha : a ≠ 0) : cubeRoot (a * (a * a)) ≠ 0 := fun e =>
  pow_ne_zero 3 ha (by rw [← cubeRoot_cube ha, e]; ring)

/-- A trit's weights give `w` times 0, 1 or -1 as `a` is `s`, `ω s` or `ω² s`, for the cube root `s` of its cube. -/
theorem trit_eval {a : Fq} (ha : a ≠ 0) (w : Fq) :
    a * (w * (sqrtMinus3 * cubeRoot (a * (a * a)))⁻¹) + a * a * -(w * (sqrtMinus3 * cubeRoot (a * (a * a)) ^ 2)⁻¹) =
      w * (if a = cubeRoot (a * (a * a)) then 0 else if a = Gyre.Circuit.ω * cubeRoot (a * (a * a)) then 1 else -1) := by
  have h3 := cubeRoot_cube ha
  have hs := cubeRoot_ne ha
  have hr := sqrtMinus3_ne
  generalize cubeRoot (a * (a * a)) = s at h3 hs ⊢
  have hu : (s⁻¹ * a) ^ 3 = 1 := by rw [mul_pow, inv_pow, h3, inv_mul_cancel₀ (pow_ne_zero _ ha)]
  have key (u : Fq) (e : s⁻¹ * a = u) : a = u * s ∧
      a * (w * (sqrtMinus3 * s)⁻¹) + a * a * -(w * (sqrtMinus3 * s ^ 2)⁻¹) = w * (sqrtMinus3⁻¹ * (u - u ^ 2)) := by
    have ea : a = u * s := by rw [← e]; field_simp
    refine ⟨ea, ?_⟩
    rw [ea]
    field_simp
    ring
  rcases Gyre.Circuit.cube_roots hu with h | h | h
  · obtain ⟨ea, e⟩ := key _ h
    rw [e, if_pos (by rw [ea, one_mul])]
    ring
  · obtain ⟨ea, e⟩ := key _ h
    have n1 : a ≠ s := fun c => omega_ne (mul_right_cancel₀ hs (by rw [← ea, c, one_mul]))
    rw [e, if_neg n1, if_pos ea, omega_gap, inv_mul_cancel₀ hr]
  · obtain ⟨ea, e⟩ := key _ h
    have n1 : a ≠ s := fun c => omega_sq_ne_one (mul_right_cancel₀ hs (by rw [← ea, c, one_mul]))
    have n2 : a ≠ Gyre.Circuit.ω * s := fun c => omega_sq_ne (mul_right_cancel₀ hs (by rw [← ea, c]))
    have g : Gyre.Circuit.ω ^ 2 - (Gyre.Circuit.ω ^ 2) ^ 2 = -sqrtMinus3 := by
      rw [← omega_gap]; linear_combination (-Gyre.Circuit.ω) * omega_cube
    rw [e, if_neg n1, if_neg n2, g, mul_neg, inv_mul_cancel₀ hr]

/-! ## The quadratic character -/

/-- Euler's criterion: the character of `x` is its power `(q - 1)/2`. -/
theorem chi_eq_pow (x : Fq) : chi x = x ^ (q / 2) := by
  unfold chi
  by_cases h0 : x = 0
  · rw [if_pos h0, h0, zero_pow (by norm_num [q])]
  rw [if_neg h0]
  by_cases hs : IsSquare x
  · rw [if_pos hs, (ZMod.euler_criterion q h0).1 hs]
  · rw [if_neg hs]
    rcases ZMod.pow_div_two_eq_neg_one_or_one q h0 with h | h
    · exact absurd ((ZMod.euler_criterion q h0).2 h) hs
    · exact h.symm

theorem chi_mul (x y : Fq) : chi (x * y) = chi x * chi y := by rw [chi_eq_pow, chi_eq_pow, chi_eq_pow, mul_pow]

theorem chi_sq {t : Fq} (ht : t ≠ 0) : chi (t * t) = 1 := by
  rw [chi, if_neg (mul_ne_zero ht ht), if_pos ⟨t, rfl⟩]

theorem one_ne_neg_one : (1 : Fq) ≠ -1 := by decide +kernel

theorem chi_ne_zero {x : Fq} (hx : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  rw [chi, if_neg hx]
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem chi_eq_one {x : Fq} (hx : x ≠ 0) : chi x = 1 ↔ IsSquare x := by
  rw [chi, if_neg hx]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne_neg_one.symm h

theorem chi_mul_self {x : Fq} (hx : x ≠ 0) : chi x * chi x = 1 := by rw [← chi_mul, chi_sq hx]

theorem five_ne : (5 : Fq) ≠ 0 := by decide +kernel

theorem chi_five : chi 5 = -1 := by
  have h : ¬ IsSquare ((5 : ℕ) : Fq) := by
    rw [isSquare_iff_sqTest (by norm_num [q]) (by norm_num)]
    decide +kernel
  rw [chi, if_neg five_ne, if_neg (by exact_mod_cast h)]

theorem chi_neg_one : chi (-1) = 1 := by
  have h : IsSquare ((8380416 : ℕ) : Fq) := by
    rw [isSquare_iff_sqTest (by norm_num [q]) (by norm_num)]
    decide +kernel
  have e : ((8380416 : ℕ) : Fq) = -1 := by decide +kernel
  rw [e] at h
  exact (chi_eq_one (neg_ne_zero.2 one_ne_zero)).2 h

/-! ## The character test -/

/-- The step after a character test turns the test's bit into the verdict that the form `φ` is a square. -/
theorem char_eval {a τ φ : Fq} (ha : a ≠ 0) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (w : Fq) :
    w * 2⁻¹ * charStep (τ * τ * (2 * a + 3 * Gyre.Circuit.root (a * a)) * φ) (Gyre.Circuit.root (a * a))
      (Gyre.Circuit.root (a * a))⁻¹ * a + w * 2⁻¹ = if IsSquare φ then w else 0 := by
  have h2 := Gyre.Circuit.two_ne
  have step : charStep (τ * τ * (2 * a + 3 * Gyre.Circuit.root (a * a)) * φ) (Gyre.Circuit.root (a * a))
      (Gyre.Circuit.root (a * a))⁻¹ * a = chi φ := by
    rcases root_cases ha with h | h <;> rw [h, charStep]
    · rw [show 2 * a + 3 * a = 5 * a by ring, chi_mul, chi_mul, chi_mul 5 a, chi_sq hτ, chi_five]
      linear_combination (chi φ * (a⁻¹ * a)) * chi_mul_self ha + chi φ * inv_mul_cancel₀ ha
    · have hn : -a ≠ 0 := neg_ne_zero.2 ha
      rw [show 2 * a + 3 * -a = -a by ring, chi_mul, chi_mul, chi_sq hτ]
      linear_combination (chi φ * ((-a)⁻¹ * -a)) * chi_mul_self hn + chi φ * inv_mul_cancel₀ hn
  rw [mul_assoc (w * 2⁻¹), step]
  by_cases hs : IsSquare φ
  · rw [if_pos hs, (chi_eq_one hφ).2 hs]
    field_simp
    ring
  · rw [if_neg hs, (chi_ne_zero hφ).resolve_left fun c => hs ((chi_eq_one hφ).1 c)]
    ring

/-- A character test on a form that is not zero opens a value that is not zero. -/
theorem char_ne {a τ φ : Fq} (ha : a ≠ 0) (hτ : τ ≠ 0) (hφ : φ ≠ 0) :
    τ * τ * (2 * a + 3 * Gyre.Circuit.root (a * a)) * φ ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hτ hτ) ?_) hφ
  rcases root_cases ha with h | h <;> rw [h]
  · rw [show 2 * a + 3 * a = 5 * a by ring]
    exact mul_ne_zero five_ne ha
  · rw [show 2 * a + 3 * -a = -a by ring]
    exact neg_ne_zero.2 ha

/-- The value that a character test opens, written with the test's bit and the root of its square. -/
theorem char_form {a : Fq} (ha : a ≠ 0) (τ φ : Fq) :
    τ * τ * (2 * a + 3 * Gyre.Circuit.root (a * a)) * φ =
      φ * τ ^ 2 * (2 * (if a = Gyre.Circuit.root (a ^ 2) then Gyre.Circuit.root (a ^ 2) else -Gyre.Circuit.root (a ^ 2)) +
        3 * Gyre.Circuit.root (a ^ 2)) := by
  rw [sq a]
  rcases root_cases ha with h | h <;> rw [h]
  · rw [if_pos rfl]; ring
  · rw [if_neg (ne_neg_self ha)]; ring

/-! ## The forms of the character tests -/

/-- The number that six bits of `R` make from place `lo` on. -/
def six (rb : Fin 23 → Bool) (lo : ℕ) : ℕ :=
  ∑ i ∈ range 6, if h : lo + i < 23 then (if rb ⟨lo + i, h⟩ then 2 ^ i else 0) else 0
/-- The carry of test 0: bit 10 of `R` if `ϑ` is odd, and 1 if not. -/
def carry0 (rb : Fin 23 → Bool) (θ : ℕ) : ℕ := if θ % 2 = 1 then (if rb 10 then 1 else 0) else 1
/-- The verdict that a value is a square, as 0 or 1. -/
def sqBit (x : Fq) : ℕ := if IsSquare x then 1 else 0
/-- The form of test 0, from the bits of `R` and `D`. -/
def formOf0 (rb : Fin 23 → Bool) (d : Fq) : Fq := wrapForm (theta d / 2 % 64) (six rb 11) (carry0 rb (theta d))
/-- The form of test 1, whose carry is the verdict of test 0. -/
def formOf1 (rb : Fin 23 → Bool) (d : Fq) : Fq := wrapForm (theta d / 128) (six rb 17) (sqBit (formOf0 rb d))
/-- The form of test 2, the borrow's, which reads the verdict of test 1 as `wrap`. -/
def formOf2 (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) : Fq :=
  borrowForm (value rb % 16) (value ub) (sqBit (formOf1 rb d))
/-- The forms of the three character tests, from the bits of `R`, the bits of `u` and `D`. -/
def formsOf (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) (j : Fin 3) : Fq :=
  ![formOf0 rb d, formOf1 rb d, formOf2 rb ub d] j

theorem formsOf_zero (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) :
    formsOf rb ub d 0 = wrapForm (theta d / 2 % 64) (six rb 11) (carry0 rb (theta d)) := rfl
theorem formsOf_one (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) :
    formsOf rb ub d 1 = wrapForm (theta d / 128) (six rb 17) (sqBit (formsOf rb ub d 0)) := rfl
theorem formsOf_two (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) :
    formsOf rb ub d 2 = borrowForm (value rb % 16) (value ub) (sqBit (formsOf rb ub d 1)) := rfl

theorem theta_lt (d : Fq) : theta d < 8192 := by
  have : q = 8380417 := rfl
  unfold theta
  omega

theorem sqBit_lt (x : Fq) : sqBit x < 2 := by unfold sqBit; split_ifs <;> omega
theorem sqBit_eq_one {x : Fq} : sqBit x = 1 ↔ IsSquare x := by unfold sqBit; split_ifs with h <;> simp [h]
theorem carry0_lt (rb : Fin 23 → Bool) (θ : ℕ) : carry0 rb θ < 2 := by unfold carry0; split_ifs <;> omega

/-- Bit `i` of 23 as 0 or 1, and 0 past the end. -/
def bitNat (rb : Fin 23 → Bool) (i : ℕ) : ℕ := if h : i < 23 then (if rb ⟨i, h⟩ then 1 else 0) else 0

theorem bitNat_le (rb : Fin 23 → Bool) (i : ℕ) : bitNat rb i ≤ 1 := by unfold bitNat; split_ifs <;> omega

theorem six_eq (rb : Fin 23 → Bool) (lo : ℕ) : six rb lo = ∑ i ∈ range 6, 2 ^ i * bitNat rb (lo + i) :=
  Finset.sum_congr rfl fun i _ => by unfold bitNat; split_ifs <;> simp

theorem value_eq (rb : Fin 23 → Bool) : value rb = ∑ i ∈ range 23, 2 ^ i * bitNat rb i := by
  rw [Finset.sum_range, value]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitNat, dif_pos i.2]
  split_ifs <;> simp

theorem six_lt (rb : Fin 23 → Bool) (lo : ℕ) : six rb lo < 64 := by
  have h0 := bitNat_le rb (lo + 0); have h1 := bitNat_le rb (lo + 1); have h2 := bitNat_le rb (lo + 2)
  have h3 := bitNat_le rb (lo + 3); have h4 := bitNat_le rb (lo + 4); have h5 := bitNat_le rb (lo + 5)
  rw [six_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

set_option synthInstance.maxSize 4096 in
theorem testBit_digits : ∀ x0 < 2, ∀ x1 < 2, ∀ x2 < 2, ∀ x3 < 2, ∀ x4 < 2, ∀ x5 < 2, ∀ j < 6,
    (0 + 2 ^ 0 * x0 + 2 ^ 1 * x1 + 2 ^ 2 * x2 + 2 ^ 3 * x3 + 2 ^ 4 * x4 + 2 ^ 5 * x5).testBit j =
      decide ([x0, x1, x2, x3, x4, x5].getD j 0 = 1) := by decide +kernel

/-- Bit `j` of the number of six bits is the bit at place `lo + j`. -/
theorem testBit_six (rb : Fin 23 → Bool) (lo j : ℕ) (hj : j < 6) (h : lo + j < 23) :
    (six rb lo).testBit j = rb ⟨lo + j, h⟩ := by
  have b (i : ℕ) : bitNat rb (lo + i) < 2 := Nat.lt_succ_of_le (bitNat_le rb _)
  have e : bitNat rb (lo + j) = 1 ↔ rb ⟨lo + j, h⟩ = true := by
    rw [bitNat, dif_pos h]
    split_ifs with c <;> simp [c]
  have g : [bitNat rb (lo + 0), bitNat rb (lo + 1), bitNat rb (lo + 2), bitNat rb (lo + 3), bitNat rb (lo + 4),
      bitNat rb (lo + 5)].getD j 0 = bitNat rb (lo + j) := by
    interval_cases j <;> rfl
  rw [six_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [testBit_digits _ (b 0) _ (b 1) _ (b 2) _ (b 3) _ (b 4) _ (b 5) j hj, g, Bool.eq_iff_iff, decide_eq_true_iff, e]

/-- The bits 10 to 22 of `R`: bit 10, then the six bits of test 0, then the six of test 1. -/
theorem value_div (rb : Fin 23 → Bool) : value rb / 1024 = bitNat rb 10 + 2 * six rb 11 + 128 * six rb 17 := by
  have hy := bitNat_le rb
  have y0 := hy 0
  have y1 := hy 1
  have y2 := hy 2
  have y3 := hy 3
  have y4 := hy 4
  have y5 := hy 5
  have y6 := hy 6
  have y7 := hy 7
  have y8 := hy 8
  have y9 := hy 9
  have y10 := hy 10
  have y11 := hy 11
  have y12 := hy 12
  have y13 := hy 13
  have y14 := hy 14
  have y15 := hy 15
  have y16 := hy 16
  have y17 := hy 17
  have y18 := hy 18
  have y19 := hy 19
  have y20 := hy 20
  have y21 := hy 21
  have y22 := hy 22
  rw [value_eq, six_eq, six_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reducePow]
  omega

theorem carry0_eq (rb : Fin 23 → Bool) (θ : ℕ) : carry0 rb θ = if θ % 2 = 1 then bitNat rb 10 else 1 := by
  rw [carry0, bitNat, dif_pos (by norm_num)]
  rfl

theorem form_zero (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) : formsOf rb ub d 0 ≠ 0 ∧ (IsSquare (formsOf rb ub d 0) ↔
    theta d / 2 % 64 < six rb 11 ∨ (theta d / 2 % 64 = six rb 11 ∧ carry0 rb (theta d) = 1)) :=
  tables.1 _ (Nat.mod_lt _ (by norm_num)) _ (six_lt rb 11) _ (carry0_lt rb _)
theorem form_one (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) : formsOf rb ub d 1 ≠ 0 ∧ (IsSquare (formsOf rb ub d 1) ↔
    theta d / 128 < six rb 17 ∨ (theta d / 128 = six rb 17 ∧ sqBit (formsOf rb ub d 0) = 1)) :=
  tables.1 _ (by have := theta_lt d; omega) _ (six_lt rb 17) _ (sqBit_lt _)
theorem form_two (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) : formsOf rb ub d 2 ≠ 0 ∧ (IsSquare (formsOf rb ub d 2) ↔
    value rb % 16 < value ub + sqBit (formsOf rb ub d 1)) :=
  tables.2 _ (Nat.mod_lt _ (by norm_num)) _ (Ahead.value_lt ub) _ (sqBit_lt _)

/-- No form vanishes. -/
theorem formsOf_ne (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) (j : Fin 3) : formsOf rb ub d j ≠ 0 := by
  match j with
  | 0 => exact (form_zero rb ub d).1
  | 1 => exact (form_one rb ub d).1
  | 2 => exact (form_two rb ub d).1

/-- The verdict of test 1 is `wrap = [⌊R/1024⌋ ≥ ϑ]`. -/
theorem wrap_eq (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) :
    sqBit (formsOf rb ub d 1) = if theta d ≤ value rb / 1024 then 1 else 0 := by
  have h : IsSquare (formsOf rb ub d 1) ↔ theta d ≤ value rb / 1024 := by
    have h10 := bitNat_le rb 10
    have h0 := six_lt rb 11
    rw [(form_one rb ub d).2, sqBit_eq_one, (form_zero rb ub d).2, value_div, carry0_eq]
    split_ifs <;> omega
  rw [sqBit]
  exact if_congr h rfl rfl

/-- The verdict of test 2 is the borrow `[R mod 16 - u - wrap < 0]`. -/
theorem borrow_eq (rb : Fin 23 → Bool) (ub : Fin 4 → Bool) (d : Fq) :
    sqBit (formsOf rb ub d 2) = if value rb % 16 < value ub + sqBit (formsOf rb ub d 1) then 1 else 0 := by
  rw [sqBit]
  exact if_congr (form_two rb ub d).2 rfl rfl

/-! ## The digit -/

/-- The circuit's digit `R mod 16 - u - wrap + 16 B`, with the verdicts of tests 1 and 2 as `wrap` and `B`, is the model's digit
`(-D - w₁) mod 16` for `w₁ = (u - X) mod 16` and the lift `X` of `x = D + R`. -/
theorem digits_eval (rb : Fin 23 → Bool) (hr : value rb < q) (ub : Fin 4 → Bool) (D : Fq) :
    ((value rb % 16 : ℕ) : Fq) - (value ub : Fq) - (sqBit (formsOf rb ub D 1) : Fq) + 16 * (sqBit (formsOf rb ub D 2) : Fq) =
      (((-((D.val : ℕ) : ZMod 16)) -
        (((value ub : ℕ) : ZMod 16) - ((GyreHelped.lift D (D + (value rb : Fq)) : ℤ) : ZMod 16))).val : Fq) := by
  have h := (Ahead.rounding_holds (D + (value rb : Fq)) (value rb : Fq) ((value ub : ℕ) : ZMod 16)).2
  have hR : ((value rb : ℕ) : Fq).val = value rb := ZMod.val_cast_of_lt hr
  have hu : ((value ub : ℕ) : ZMod 16).val = value ub := ZMod.val_cast_of_lt (Ahead.value_lt ub)
  simp only [add_sub_cancel_right, hR, hu] at h
  rw [← h, borrow_eq, wrap_eq]
  change _ = (((((value rb % 16 : ℕ) : ℤ) - (value ub : ℕ) - ((if theta D ≤ value rb / 1024 then 1 else 0 : ℕ) : ℤ)) +
    16 * (if ((value rb % 16 : ℕ) : ℤ) - (value ub : ℕ) - ((if theta D ≤ value rb / 1024 then 1 else 0 : ℕ) : ℤ) < 0
      then 1 else 0) : ℤ) : Fq)
  generalize (if theta D ≤ value rb / 1024 then 1 else 0 : ℕ) = w
  generalize value rb % 16 = r
  generalize value ub = u
  by_cases c : r < u + w
  · rw [if_pos c, if_pos (by omega)]
    push_cast
    ring
  · rw [if_neg c, if_neg (by omega)]
    push_cast
    ring

/-- The same, as the coefficient of `digits` at a place where `x = D + R` and `u` is the number of its four bits. -/
theorem digits_coeff (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) (rb : Fin 23 → Bool) (hr : value rb < q)
    (ub : Fin 4 → Bool) (hx : x k = d k + (value rb : Fq)) (hu : u k = ((value ub : ℕ) : ZMod 16)) :
    ((value rb % 16 : ℕ) : Fq) - (value ub : Fq) - (sqBit (formsOf rb ub (d k) 1) : Fq) +
      16 * (sqBit (formsOf rb ub (d k) 2) : Fq) = digits d (rounded d x u) k := by
  rw [digits_eval rb hr ub (d k), digits, rounded, hx, hu]

/-! ## The picks -/

/-- The rule that keeps the first candidates that pass keeps distinct candidates that passed. -/
theorem pickFirst_good (c n : ℕ) : Ahead.Pick.Good (pickFirst c n) := by
  intro pass f h
  unfold pickFirst at h
  split_ifs at h with hn
  obtain rfl := Option.some.inj h
  refine ⟨fun i j e => Fin.ext ?_, fun i => ?_⟩
  · exact ((List.nodup_finRange c).filter pass).getElem_inj_iff.1 e
  · exact (List.mem_filter.1 (List.getElem_mem _)).2

/-- It succeeds when every candidate passes and there are enough of them. -/
theorem pickFirst_all {c n : ℕ} (h : n ≤ c) : (pickFirst c n fun _ => true).isSome := by
  unfold pickFirst
  rw [dif_pos (by simpa using h)]
  rfl
end GyreHelped.Engine.Circuit
