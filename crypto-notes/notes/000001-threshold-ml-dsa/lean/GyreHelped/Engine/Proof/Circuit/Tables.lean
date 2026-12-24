import GyreHelped.Engine.Statement.Circuit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
/-! # The tables of the character tests

Euler's criterion turns each case into a power modulo `q`: a nonzero `x` is a square exactly when `x^((q - 1)/2) ≡ 1`. The
powers are taken by repeated squaring, which the kernel runs on all 8,192 cases of the wrap tests and all 512 of the borrow. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Common Finset

instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-- Powers modulo `p` by repeated squaring, for exponents below `2^f`. -/
def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | f + 1, a, e => if e % 2 = 1 then a * powMod p f (a * a % p) (e / 2) % p else powMod p f (a * a % p) (e / 2)

theorem powMod_eq (p f a e : ℕ) (h : e < 2 ^ f) : powMod p f a e = a ^ e % p := by
  induction f generalizing a e with
  | zero => obtain rfl : e = 0 := by simpa using h
            simp [powMod]
  | succ f ih =>
    have e2 : (a * a % p) ^ (e / 2) % p = a ^ (2 * (e / 2)) % p := by rw [← Nat.pow_mod, pow_mul, sq]
    rw [powMod, ih _ _ (by rw [pow_succ] at h; omega), e2]
    split_ifs with c
    · rw [Nat.mul_mod_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · rw [show 2 * (e / 2) = e by omega]

/-- The test of Euler's criterion on a number below `q`. -/
def sqTest (x : ℕ) : Bool := powMod q 23 x (q / 2) == 1

theorem isSquare_iff_sqTest {x : ℕ} (hx : x < q) (h0 : x ≠ 0) : IsSquare (x : Fq) ↔ sqTest x = true := by
  have hx0 : (x : Fq) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hx)
  rw [ZMod.euler_criterion q hx0, sqTest, beq_iff_eq, powMod_eq _ _ _ _ (by norm_num [q])]
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, show (1 : Fq) = ((1 : ℕ) : Fq) by simp]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.one_mod_eq_one.2 (by norm_num [q])]

/-- A wrap test's form as a number below `q`. -/
def wrapNat (τ b c : ℕ) : ℕ :=
  (table τ 4 + c + ((List.range 6).map fun i => if b.testBit i then table τ (column i) else 0).sum) % q
/-- The borrow's form as a number below `q`. -/
def borrowNat (r u w : ℕ) : ℕ := (48140 + r % 8 + 6846142 * (r / 8) + 3222806 * (u / 8) + (2 * q - u % 8 - w)) % q

theorem wrapForm_eq (τ b c : ℕ) : wrapForm τ b c = (wrapNat τ b c : Fq) := by
  rw [wrapNat, ZMod.natCast_mod, wrapForm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero, List.map_append, List.map_cons,
    List.map_nil, List.nil_append, List.sum_append, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem borrowForm_eq {r u w : ℕ} (hu : u < 16) (hw : w < 2) : borrowForm r u w = (borrowNat r u w : Fq) := by
  rw [borrowNat, ZMod.natCast_mod, borrowForm]
  have h : u % 8 + w ≤ 2 * q := by have := Nat.mod_lt u (show 8 > 0 by norm_num); norm_num [q]; omega
  rw [show 2 * q - u % 8 - w = 2 * q - (u % 8 + w) by omega]
  push_cast [Nat.cast_sub h]
  have hq : (8380417 : Fq) = 0 := by decide
  rw [hq]
  ring

theorem wrap_cases : ∀ τ < 64, ∀ b < 64, ∀ c < 2, wrapNat τ b c ≠ 0 ∧
    (sqTest (wrapNat τ b c) = true ↔ τ < b ∨ (τ = b ∧ c = 1)) := by decide +kernel

theorem borrow_cases : ∀ r < 16, ∀ u < 16, ∀ w < 2, borrowNat r u w ≠ 0 ∧
    (sqTest (borrowNat r u w) = true ↔ r < u + w) := by decide +kernel

theorem wrapNat_lt (τ b c : ℕ) : wrapNat τ b c < q := Nat.mod_lt _ (by norm_num [q])
theorem borrowNat_lt (r u w : ℕ) : borrowNat r u w < q := Nat.mod_lt _ (by norm_num [q])

theorem natCast_ne_zero {x : ℕ} (hx : x < q) (h0 : x ≠ 0) : (x : Fq) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hx)

/-- **Tables.** -/
theorem tables : Tables := by
  refine ⟨fun τ hτ b hb c hc => ?_, fun r hr u hu w hw => ?_⟩
  · obtain ⟨h0, h1⟩ := wrap_cases τ hτ b hb c hc
    rw [wrapForm_eq]
    exact ⟨natCast_ne_zero (wrapNat_lt _ _ _) h0, (isSquare_iff_sqTest (wrapNat_lt _ _ _) h0).trans h1⟩
  · obtain ⟨h0, h1⟩ := borrow_cases r hr u hu w hw
    rw [borrowForm_eq hu hw]
    exact ⟨natCast_ne_zero (borrowNat_lt _ _ _) h0, (isSquare_iff_sqTest (borrowNat_lt _ _ _) h0).trans h1⟩
end GyreHelped.Engine.Circuit
