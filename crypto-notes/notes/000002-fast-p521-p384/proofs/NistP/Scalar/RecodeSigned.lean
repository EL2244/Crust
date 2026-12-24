import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import NistP.Scalar.RecodeThm

/-!
# Sums of digits `±1` over sets of bit positions

An odd `K < 2 ^ t` is the sum of `±2 ^ i` over `i < t` (references in `Recode`).  A signed odd digit of
any width, a merged digit, a column of a scalar that is split into parts, a comb's tooth and every
partial sum of these is the sum over some set `M` of bit positions, `sval H M = 2 (H &&& M) - M`.
So the question whether an addition can be exceptional is a question about bit masks, as in Wuille's
program for the comb of libsecp256k1 (linked in its issue 1051, 2022).
-/
namespace NistP

/-! ## Masks -/

theorem or_eq_add_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have h2 : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, h]
    have h3 := ih (a / 2) (by omega) h2
    rw [← Nat.or_div_two] at h3
    have h4 := @Nat.or_mod_two_eq_one a b
    have h5 := @Nat.and_mod_two_eq_one a b
    rw [h] at h5
    omega

theorem xor_eq_add_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a ^^^ b = a + b := by
  rw [← or_eq_add_of_and_eq_zero h]
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at this
  rw [Nat.testBit_xor, Nat.testBit_or]
  revert this
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem and_mul_pow_eq_zero {a k : ℕ} (h : a < 2 ^ k) (b : ℕ) : a &&& (2 ^ k * b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · simp; omega
  · have : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

theorem span_eq (p w : ℕ) : span p w = 2 ^ p * (2 ^ w - 1) := by
  rw [span, Nat.shiftLeft_eq, Nat.mul_comm]

/-! ## Basic properties -/

@[simp] theorem sval_zero (H : ℕ) : sval H 0 = 0 := by simp [sval]

/-- STATUS: A sum of `±2 ^ i` over the bit positions of `M` is at most `M` in size. -/
theorem abs_sval_le (H M : ℕ) : |sval H M| ≤ M := by
  have : H &&& M ≤ M := Nat.and_le_right
  rw [sval, abs_le]; constructor <;> omega

/-- STATUS: Sums over disjoint sets of bit positions add. -/
theorem sval_or {M₁ M₂ : ℕ} (h : M₁ &&& M₂ = 0) (H : ℕ) :
    sval H (M₁ ||| M₂) = sval H M₁ + sval H M₂ := by
  have h' : (H &&& M₁) &&& (H &&& M₂) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
    revert this
    cases H.testBit i <;> cases M₁.testBit i <;> simp
  rw [sval, sval, sval, Nat.and_or_distrib_left, or_eq_add_of_and_eq_zero h',
    or_eq_add_of_and_eq_zero h]
  push_cast; ring

theorem sval_add {M₁ M₂ : ℕ} (h : M₁ &&& M₂ = 0) (H : ℕ) :
    sval H (M₁ + M₂) = sval H M₁ + sval H M₂ := by
  rw [← or_eq_add_of_and_eq_zero h, sval_or h]

/-- Moving the bit positions up by `j` multiplies by `2 ^ j`. -/
theorem sval_pow_mul (H M j : ℕ) : sval H (2 ^ j * M) = 2 ^ j * sval (H >>> j) M := by
  have : H &&& (2 ^ j * M) = 2 ^ j * (H >>> j &&& M) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_shiftRight]
    by_cases hi : j ≤ i
    · simp [hi]
    · simp [hi]
  rw [sval, sval, this]; push_cast; ring

/-- STATUS: Doubling a sum moves its bit positions up by one. -/
theorem sval_two_mul (H s M : ℕ) : sval (H >>> s) (2 * M) = 2 * sval (H >>> (s + 1)) M := by
  have := sval_pow_mul (H >>> s) M 1
  rwa [pow_one, pow_one, ← Nat.shiftRight_add] at this

theorem sval_odd (H : ℕ) {M : ℕ} (h : M % 2 = 1) : sval H M % 2 = 1 := by
  rw [sval]; omega

/-- STATUS: If `2 ^ j` divides `M`, the sum over `M` is congruent to `M` modulo `2 ^ (j + 1)`: the sum has
the 2-adic valuation of its lowest place. -/
theorem sval_modEq (H : ℕ) {M j : ℕ} (h : 2 ^ j ∣ M) : (2 : ℤ) ^ (j + 1) ∣ sval H M - M := by
  obtain ⟨c, rfl⟩ := h
  rw [sval_pow_mul]
  refine ⟨((H >>> j &&& c : ℕ) : ℤ) - c, ?_⟩
  rw [sval]; push_cast; ring

theorem exists_pow_mul_odd {M : ℕ} (h : M ≠ 0) : ∃ j c, M = 2 ^ j * c ∧ c % 2 = 1 := by
  obtain ⟨j, c, hc, e⟩ := Nat.exists_eq_two_pow_mul_odd h
  exact ⟨j, c, e, Nat.odd_iff.1 hc⟩

/-- STATUS: A sum over a nonempty set of bit positions is not zero. -/
theorem sval_ne_zero (H : ℕ) {M : ℕ} (h : M ≠ 0) : sval H M ≠ 0 := by
  obtain ⟨j, c, rfl, hc⟩ := exists_pow_mul_odd h
  rw [sval_pow_mul]
  have := sval_odd (H >>> j) hc
  exact mul_ne_zero (by positivity) (by omega)

theorem sval_eq_zero_iff (H M : ℕ) : sval H M = 0 ↔ M = 0 :=
  ⟨fun h => by_contra fun h' => sval_ne_zero H h' h, fun h => by simp [h]⟩

/-- Inverting the signs at the bit positions of `M ⊆ F` takes the sum over `M` off twice. -/
theorem sval_xor_of_subset {M F : ℕ} (h : M &&& F = M) (H : ℕ) :
    sval (H ^^^ M) F = sval H F - 2 * sval H M := by
  have hb : ∀ i, M.testBit i = true → F.testBit i = true := by
    intro i hi
    have := congrArg (·.testBit i) h
    simpa [Nat.testBit_and, hi] using this
  -- split `F` into `M` and the rest
  have key : ∀ {a b c : ℕ}, (∀ i, c.testBit i = (a.testBit i || b.testBit i)) →
      (∀ i, (a.testBit i && b.testBit i) = false) → c = a + b := by
    intro a b c h1 h2
    rw [← or_eq_add_of_and_eq_zero (Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, h2, Nat.zero_testBit])]
    exact Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_or, h1]
  have e1 : (H ^^^ M) &&& F = (H &&& (F ^^^ M)) + ((H ^^^ M) &&& M) := by
    apply key <;> intro i <;> have := hb i <;> simp only [Nat.testBit_and, Nat.testBit_xor] <;>
      revert this <;> cases H.testBit i <;> cases M.testBit i <;> cases F.testBit i <;> simp
  have e2 : H &&& F = (H &&& (F ^^^ M)) + (H &&& M) := by
    apply key <;> intro i <;> have := hb i <;> simp only [Nat.testBit_and, Nat.testBit_xor] <;>
      revert this <;> cases H.testBit i <;> cases M.testBit i <;> cases F.testBit i <;> simp
  have e3 : M = ((H ^^^ M) &&& M) + (H &&& M) := by
    apply key <;> intro i <;> simp only [Nat.testBit_and, Nat.testBit_xor] <;>
      cases H.testBit i <;> cases M.testBit i <;> simp
  simp only [sval]
  omega

/-- STATUS: Inverting all signs of a sum negates it. -/
theorem sval_xor_self (H M : ℕ) : sval (H ^^^ M) M = -sval H M := by
  rw [sval_xor_of_subset (Nat.and_self M)]; ring

/-- The digit `±1` at place `i`. -/
def signAt (H i : ℕ) : ℤ := if H.testBit i then 1 else -1

theorem sval_two_pow (H i : ℕ) : sval H (2 ^ i) = signAt H i * 2 ^ i := by
  rw [sval, Nat.and_two_pow, signAt]
  cases H.testBit i <;> simp; ring

/-- STATUS: `sval H M` is the sum of `±2 ^ i` over the set bits `i` of `M`, with the sign given by bit `i`
of `H`. -/
theorem sval_eq_sum (H : ℕ) {M t : ℕ} (h : M < 2 ^ t) :
    sval H M = ∑ i ∈ Finset.range t, if M.testBit i then signAt H i * 2 ^ i else 0 := by
  induction t generalizing M with
  | zero => simp at h; simp [h]
  | succ t ih =>
    have hlt : M % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
    have hq : M / 2 ^ t < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; omega
    have e : M = M % 2 ^ t + 2 ^ t * (M / 2 ^ t) := (Nat.mod_add_div _ _).symm
    rw [Finset.sum_range_succ]
    conv_lhs => rw [e, sval_add (and_mul_pow_eq_zero hlt _), ih hlt]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 hi]
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      generalize M / 2 ^ t = q at hq
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp [sval_two_pow]

/-! ## The recoding -/

theorem signBits_eq {t : ℕ} (ht : 1 ≤ t) (K : ℕ) : signBits t K = K / 2 + 2 ^ (t - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [signBits, Nat.shiftRight_eq_div_pow, pow_succ]; simp; omega

/-- STATUS: An odd `K < 2 ^ t` is the sum of its `t` digits `±2 ^ i`. -/
theorem sval_signBits {t K : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ t) :
    sval (signBits t K) (2 ^ t - 1) = K := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [signBits_eq (by omega), sval, Nat.and_two_pow_sub_one_of_lt_two_pow]
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    simp only [Nat.add_sub_cancel, pow_succ] at *; omega
  · simp only [Nat.add_sub_cancel, pow_succ] at *; omega

/-- A window of `±1` digits is the signed odd digit there. -/
theorem sval_window (X p w : ℕ) : sval (X >>> 1 >>> p) (2 ^ w - 1) = oddDigit X p w := by
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [oddDigit_eq, sval, Nat.and_two_pow_sub_one_eq_mod, bitsAt, ← Nat.shiftRight_add, Nat.add_comm 1,
    Nat.cast_sub this]
  push_cast; ring

/-- STATUS: The sum over `w` consecutive bit positions is a signed odd digit of width `w` (of `K + 2 ^ t`, so
that the top digit is one of them). -/
theorem sval_span (t K s p w : ℕ) :
    sval (signBits t K >>> s) (span p w) = 2 ^ p * oddDigit (K + 2 ^ t) (s + p) w := by
  rw [span_eq, sval_pow_mul, ← Nat.shiftRight_add, signBits, sval_window]

/-- The sum over all bit positions from `p` on is the prefix of the regular recoding. -/
theorem sval_top {K p w : ℕ} (hK : K < 2 ^ (p + w)) (hw : 1 ≤ w) :
    sval (signBits (p + w) K >>> p) (2 ^ w - 1) = oddPrefix K p := by
  rw [signBits, sval_window, oddDigit_top hK hw]

/-! ## Additions that are never exceptional -/

theorem nzMod_sval {n M : ℕ} (H : ℕ) (h0 : M ≠ 0) (h : M < n) : NzMod n (sval H M) :=
  nzMod_of_abs_lt (sval_ne_zero H h0) (lt_of_le_of_lt (abs_sval_le H M) (by exact_mod_cast h))

/-- STATUS: Two sums with different lowest bit positions (over any sets of bit positions, with any signs), of total
size below `n`, are finite and neither equal nor opposite modulo `n`. -/
theorem addOkZ_sval_of_val {n M₁ M₂ j : ℕ} (H₁ H₂ : ℕ) (h₁ : M₁ % 2 ^ (j + 1) = 2 ^ j)
    (h₂ : M₂ % 2 ^ (j + 1) = 0) (h0 : M₂ ≠ 0) (h : M₁ + M₂ < n) :
    AddOkZ n (sval H₁ M₁) (sval H₂ M₂) := by
  have hp : 0 < 2 ^ j := by positivity
  have e₁ := Nat.div_add_mod M₁ (2 ^ (j + 1))
  have e₂ := Nat.div_add_mod M₂ (2 ^ (j + 1))
  rw [h₁] at e₁; rw [h₂] at e₂
  have e₁' : M₁ = 2 ^ j * (2 * (M₁ / 2 ^ (j + 1)) + 1) := by rw [pow_succ] at *; linarith
  have e₂' : M₂ = 2 ^ j * (2 ^ 1 * (M₂ / 2 ^ (j + 1))) := by rw [pow_one, pow_succ] at *; linarith
  have a₁ := abs_sval_le H₁ M₁
  have a₂ := abs_sval_le H₂ M₂
  have hne : ∀ s : ℤ, sval H₁ M₁ ≠ s * sval H₂ M₂ := by
    intro s e
    rw [e₁', e₂', sval_pow_mul, sval_pow_mul, sval_pow_mul, mul_left_comm] at e
    have e' := mul_left_cancel₀ (by positivity) e
    have := sval_odd (H₁ >>> j) (M := 2 * (M₁ / 2 ^ (j + 1)) + 1) (by omega)
    rw [e', mul_left_comm, pow_one] at this
    omega
  refine addOkZ_of_small (sval_ne_zero _ (by omega)) (sval_ne_zero _ h0) ?_ ?_ ?_
  · simpa using hne 1
  · simpa using hne (-1)
  · have : ((M₁ + M₂ : ℕ) : ℤ) < n := by exact_mod_cast h
    push_cast at this; linarith

/-- STATUS: Two sums over disjoint nonempty sets of bit positions, of total size below `n`, are finite and
neither equal nor opposite modulo `n`. -/
theorem addOkZ_sval_of_disjoint {n M₁ M₂ : ℕ} (H : ℕ) (hd : M₁ &&& M₂ = 0) (h₁ : M₁ ≠ 0)
    (h₂ : M₂ ≠ 0) (h : M₁ + M₂ < n) : AddOkZ n (sval H M₁) (sval H M₂) := by
  refine ⟨nzMod_sval H h₁ (by omega), nzMod_sval H h₂ (by omega), ?_, ?_⟩
  · have hs : M₂ &&& (M₁ ||| M₂) = M₂ := Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_and, Nat.testBit_or]; cases M₂.testBit i <;> simp
    have := sval_xor_of_subset hs H
    rw [sval_or hd H, or_eq_add_of_and_eq_zero hd] at this
    rw [show sval H M₁ - sval H M₂ = sval (H ^^^ M₂) (M₁ + M₂) by rw [this]; ring]
    exact nzMod_sval _ (by omega) h
  · rw [← sval_add hd]; exact nzMod_sval _ (by omega) h

/-! ## The last addition -/

theorem xor_two_mul_odd {K : ℕ} (hK : K % 2 = 1) (M : ℕ) : (K ^^^ 2 * M) % 2 = 1 := by
  rw [Nat.xor_mod_two_eq_one]; omega

/-- Taking the sum over `M` off twice inverts the bits of `K` one above the bit positions of `M`. -/
theorem sub_two_sval {t K M : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ t) (hM : 2 * M < 2 ^ t) :
    (K : ℤ) - 2 * sval (signBits t K) M = (K ^^^ 2 * M : ℕ) := by
  have hlt' : K ^^^ 2 * M < 2 ^ t := Nat.xor_lt_two_pow hlt hM
  have hx : ∀ {a : ℕ}, a < 2 ^ t → a + 2 ^ t = a ^^^ 2 ^ t := fun h =>
    (xor_eq_add_of_and_eq_zero (by simpa using and_mul_pow_eq_zero h 1)).symm
  have e : signBits t (K ^^^ 2 * M) = signBits t K ^^^ M := by
    rw [signBits, signBits, hx hlt, hx hlt', Nat.xor_assoc, Nat.xor_comm (2 * M), ← Nat.xor_assoc,
      Nat.shiftRight_xor_distrib]
    congr 1
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [← sval_signBits (xor_two_mul_odd hK M) hlt', e,
    sval_xor_of_subset (Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)), sval_signBits hK hlt]

theorem natCast_dvd_iff_of_odd {n a : ℕ} (ha : a % 2 = 1) (h : a < 3 * n) :
    (n : ℤ) ∣ (a : ℤ) ↔ a = n := by
  refine ⟨fun hd => ?_, fun e => e ▸ dvd_rfl⟩
  have := eq_of_odd_dvd (a := a) (by omega) (by rw [abs_of_nonneg (by positivity)]; omega) hd
  omega

/-- STATUS: The last addition.  Let `K < 2 ^ t ≤ 3 n` be odd and `c` the sum over a set `M` of bit positions
without the top one, added last to `K - c`.  The operands are opposite modulo `n` exactly for `K = n`,
and equal exactly for `K = n` with the bits one above the bit positions of `M` inverted. -/
theorem last_addition {n t K M : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ t) (ht : 2 ^ t ≤ 3 * n)
    (hM : 2 * M < 2 ^ t) :
    ((n : ℤ) ∣ (K - sval (signBits t K) M) + sval (signBits t K) M ↔ K = n) ∧
    ((n : ℤ) ∣ (K - sval (signBits t K) M) - sval (signBits t K) M ↔ K = n ^^^ 2 * M) := by
  constructor
  · rw [sub_add_cancel]; exact natCast_dvd_iff_of_odd hK (by omega)
  · rw [sub_sub, ← two_mul, sub_two_sval hK hlt hM,
      natCast_dvd_iff_of_odd (xor_two_mul_odd hK M) (lt_of_lt_of_le (Nat.xor_lt_two_pow hlt hM) ht)]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp

/-- STATUS: For odd `n`, `badScalar n w` is `n` with bits `1 .. w` inverted. -/
theorem badScalar_eq_xor {n : ℕ} (hn : n % 2 = 1) (w : ℕ) : badScalar n w = n ^^^ 2 * span 0 w := by
  have hp : 0 < 2 ^ w := by positivity
  have hlt : n < 2 ^ (n + w + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hM : 2 * span 0 w < 2 ^ (n + w + 1) := by
    have : 2 ^ (w + 1) ≤ 2 ^ (n + w + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [span_eq, pow_succ 2 w] at *; omega
  have h := sub_two_sval hn hlt hM
  have h2 := sval_span (n + w + 1) n 0 0 w
  rw [Nat.shiftRight_zero, oddDigit_add_pow (by omega), oddDigit, oddPrefix_zero hn] at h2
  rw [h2] at h
  have hm := Nat.mod_lt n (show 2 ^ (w + 1) > 0 by positivity)
  have hle := Nat.mod_le n (2 ^ (w + 1))
  rw [badScalar]
  rw [pow_succ] at *
  omega

/-! ## The lemma on odd digits in its usual form -/

section
variable {w : ℕ} {d : ℕ → ℤ}

/-- The sum of `d i * 2 ^ (w i)` over a set of bit positions. -/
def digitSum (w : ℕ) (d : ℕ → ℤ) (A : Finset ℕ) : ℤ := ∑ i ∈ A, d i * 2 ^ (w * i)

/-- STATUS: A sum of odd digits `d i * 2 ^ (w i)` over a nonempty set of bit positions is `2 ^ (w m)` times an
odd number, `m` the lowest bit position. -/
theorem digitSum_val (hw : 1 ≤ w) (hd : ∀ i, d i % 2 = 1) {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ c : ℤ, c % 2 = 1 ∧ digitSum w d A = 2 ^ (w * A.min' hA) * c := by
  set m := A.min' hA
  have hm : m ∈ A := A.min'_mem hA
  have : (2 : ℤ) ^ (w * m) * 2 ∣ ∑ i ∈ A.erase m, d i * 2 ^ (w * i) := by
    refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_left ?_ _
    rw [← pow_succ]
    apply pow_dvd_pow
    have h1 : m ≤ i := A.min'_le i (Finset.mem_of_mem_erase hi)
    have h2 : i ≠ m := Finset.ne_of_mem_erase hi
    have : w * (m + 1) ≤ w * i := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨c, hc⟩ := this
  refine ⟨d m + 2 * c, by have := hd m; omega, ?_⟩
  rw [digitSum, ← Finset.add_sum_erase _ _ hm, hc]; ring

/-- STATUS: The odd-digit lemma.  Two sums of odd digits over disjoint nonempty sets of bit positions, whose
sizes add up to less than `n`, are finite and neither equal nor opposite modulo `n`. -/
theorem addOkZ_digitSum {n : ℕ} (hw : 1 ≤ w) (hd : ∀ i, d i % 2 = 1) {A B : Finset ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (h : |digitSum w d A| + |digitSum w d B| < n) :
    AddOkZ n (digitSum w d A) (digitSum w d B) := by
  obtain ⟨a, ha, ea⟩ := digitSum_val hw hd hA
  obtain ⟨b, hb, eb⟩ := digitSum_val hw hd hB
  have hne : A.min' hA ≠ B.min' hB := fun e =>
    Finset.disjoint_left.1 hAB (A.min'_mem hA) (e ▸ B.min'_mem hB)
  have key : ∀ {i j : ℕ} {a b : ℤ}, i < j → a % 2 = 1 →
      (2 : ℤ) ^ (w * i) * a ≠ 2 ^ (w * j) * b := by
    intro i j a b hij ha e
    have : w * (i + 1) ≤ w * j := Nat.mul_le_mul_left _ hij
    rw [Nat.mul_succ] at this
    obtain ⟨r, hr⟩ : ∃ r, w * j = w * i + (r + 1) := ⟨w * j - w * i - 1, by omega⟩
    rw [hr, pow_add, mul_assoc] at e
    have e' := mul_left_cancel₀ (by positivity) e
    rw [pow_succ', mul_assoc] at e'
    omega
  have key2 : ∀ b : ℤ, b % 2 = 1 → (2 : ℤ) ^ (w * A.min' hA) * a ≠ 2 ^ (w * B.min' hB) * b := by
    intro b hb
    rcases lt_or_gt_of_ne hne with h | h
    · exact key h ha
    · exact (key h hb).symm
  refine addOkZ_of_small ?_ ?_ ?_ ?_ h
  · rw [ea]; exact mul_ne_zero (by positivity) (by omega)
  · rw [eb]; exact mul_ne_zero (by positivity) (by omega)
  · rw [ea, eb]; exact key2 b hb
  · rw [ea, eb, ← mul_neg]; exact key2 (-b) (by omega)

end

example : sval (signBits 8 77) 255 = 77 ∧ sval (signBits 8 77) 0b1010 = -6 := by decide

end NistP
