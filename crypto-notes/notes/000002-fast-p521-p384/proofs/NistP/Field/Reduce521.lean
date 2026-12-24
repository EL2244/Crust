import NistP.Field.Fold
import NistP.Spec.P521
import Mathlib.Data.Nat.Prime.Basic

/-!
# Reduction modulo a Mersenne number `2^N - 1`, and `p = 2^521 - 1`

The fold is standard (SP 800-186, G.1.4; Granger and Scott, ePrint 2014/852).
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

/-- STATUS: The Mersenne fold lo + hi keeps the residue modulo 2^N - 1. -/
theorem mers_fold_modEq (N x : ℕ) : fold N 1 x ≡ x [MOD 2 ^ N - 1] :=
  fold_modEq (two_pow_modEq_sub Nat.one_le_two_pow) x

/-- A fold at a higher position `N + s`, such as a word boundary, has the factor `2^s`. -/
theorem mers_fold_shift_modEq (N s x : ℕ) : fold (N + s) (2 ^ s) x ≡ x [MOD 2 ^ N - 1] := by
  apply fold_modEq
  simpa [pow_add] using (two_pow_modEq_sub (k := N) Nat.one_le_two_pow).mul_right (2 ^ s)

/-- STATUS: The product of two numbers below 2^N, folded twice, lies in [0, 2^N - 1]. -/
theorem mers_mul_fold_le {N a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) :
    fold N 1 (fold N 1 (a * b)) ≤ 2 ^ N - 1 := by
  have hp : 0 < 2 ^ N := by positivity
  have h1 : a * b / 2 ^ N < 2 ^ N - 1 ∨ 2 ^ N = 1 := by
    rcases Nat.eq_or_lt_of_le hp with h | h
    · exact Or.inr h.symm
    · left
      rw [Nat.div_lt_iff_lt_mul hp]
      calc a * b ≤ (2 ^ N - 1) * b := Nat.mul_le_mul_right _ (by omega)
        _ < (2 ^ N - 1) * 2 ^ N := Nat.mul_lt_mul_of_pos_left hb (by omega)
  rcases h1 with h1 | h1
  · have h2 : a * b % 2 ^ N < 2 ^ N := Nat.mod_lt _ hp
    have : fold N 1 (fold N 1 (a * b)) < 2 ^ N :=
      fold_lt_two_pow (A := 2 ^ N - 1) (by rw [fold]; omega) (by omega)
    omega
  · obtain rfl : a = 0 := by omega
    simp [fold]

theorem fold_one_eq_zero {N x : ℕ} : fold N 1 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := Nat.mod_add_div x (2 ^ N)
    have h1 : x % 2 ^ N = 0 := by rw [fold] at h; omega
    have h2 : x / 2 ^ N = 0 := by rw [fold] at h; omega
    rw [h1, h2] at this; omega
  · rintro rfl; simp [fold]

/-- STATUS: Modulo a Mersenne prime p, the product of two canonical residues folded twice is
already canonical: no comparison with p is needed. -/
theorem mers_mul_fold_canonical {N a b : ℕ} (hp : (2 ^ N - 1).Prime) (ha : a < 2 ^ N - 1)
    (hb : b < 2 ^ N - 1) : fold N 1 (fold N 1 (a * b)) = a * b % (2 ^ N - 1) := by
  have h1 := mers_mul_fold_le (N := N) (a := a) (b := b) (by omega) (by omega)
  have h2 : fold N 1 (fold N 1 (a * b)) ≡ a * b [MOD 2 ^ N - 1] :=
    (mers_fold_modEq _ _).trans (mers_fold_modEq _ _)
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · exfalso
    rw [h] at h2
    have h3 : 2 ^ N - 1 ∣ a * b := (Nat.modEq_zero_iff_dvd.1 (h2.symm.trans (by simp [Nat.ModEq])))
    have h4 : a * b = 0 := by
      rcases (Nat.Prime.dvd_mul hp).1 h3 with h5 | h5
      · rw [Nat.eq_zero_of_dvd_of_lt h5 ha, zero_mul]
      · rw [Nat.eq_zero_of_dvd_of_lt h5 hb, mul_zero]
    rw [h4, fold_one_eq_zero.2 rfl, fold_one_eq_zero.2 rfl] at h
    omega
  · rw [← h2, Nat.mod_eq_of_lt h]

/-- STATUS: With one factor shifted left by s bits, the part of the product above bit N + s (a word
boundary) and the part below it shifted back add up to the Mersenne fold of a b. -/
theorem mers_fold_preshift (N s a b : ℕ) :
    a * (b * 2 ^ s) / 2 ^ (N + s) + a * (b * 2 ^ s) % 2 ^ (N + s) / 2 ^ s = fold N 1 (a * b) := by
  have hs : 0 < 2 ^ s := by positivity
  rw [← mul_assoc, pow_add, Nat.mul_div_mul_right _ _ hs, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ hs, fold, one_mul, add_comm]

/-- STATUS: The canonical value modulo 2^N - 1 by adding the high part and one: right whenever
one fold is below twice the modulus. -/
theorem mersCanon_spec {N x : ℕ} (h : fold N 1 x < 2 * (2 ^ N - 1)) :
    mersCanon N x = x % (2 ^ N - 1) := by
  have hp : 0 < 2 ^ N := by positivity
  rw [← mers_fold_modEq N x]
  have e : x % 2 ^ N + (x / 2 ^ N + 1) = fold N 1 x + 1 := by rw [fold]; omega
  simp only [mersCanon, e]
  generalize fold N 1 x = v at *
  rcases lt_or_ge (v + 1) (2 ^ N) with h1 | h1
  · rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : (v + 1) / 2 ^ N = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h3 := Nat.mod_add_div (v + 1) (2 ^ N)
    rw [h2] at h3 ⊢
    exact eq_mod_of_lt_two_mul (by omega) (by omega)

/-- STATUS: Moving the lowest bit to bit N - 1 (a rotation, for x below 2^N) computes halfMod for
the modulus 2^N - 1, the half modulo it (halfMod_spec). -/
theorem mersHalf_eq {N : ℕ} (hN : 0 < N) (x : ℕ) : mersHalf N x = halfMod (2 ^ N - 1) x := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hp : 0 < 2 ^ n := by positivity
  rw [halfMod_eq_shift (by rw [pow_succ]; omega), mersHalf]
  congr 2
  rw [Nat.add_sub_cancel, pow_succ]; omega

/-- STATUS: Negation modulo 2^N - 1 is the complement of the N bits. -/
theorem mers_neg_eq_xor {N x : ℕ} (h : x < 2 ^ N) : (2 ^ N - 1) ^^^ x = 2 ^ N - 1 - x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, add_comm 1 x,
    Nat.testBit_two_pow_sub_succ h]
  by_cases hi : i < N
  · simp [hi]
  · have : x.testBit i = false :=
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, this]

theorem packOr_eq {s : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ s) : packOr s l = hornerN (2 ^ s) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [packOr, hornerN, ih fun y hy => h y (List.mem_cons_of_mem _ hy), Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (h x List.mem_cons_self), Nat.shiftLeft_eq]
    ring

/-! ## P-521 -/

local notation "p521" => params521.p

/-- STATUS: P-521: the product of two canonical residues, folded twice, is canonical. -/
theorem mul_fold_canonical521 {a b : ℕ} (ha : a < p521) (hb : b < p521) :
    fold 521 1 (fold 521 1 (a * b)) = a * b % p521 := by
  have h := P521.p_prime
  rw [show P521.p = p521 from rfl] at h
  rw [params521_p] at *
  exact mers_mul_fold_canonical h ha hb

/-- STATUS: P-521: any number below 2^576 is made canonical by one fold and the addition of one
(on values). -/
theorem mersCanon521 {x : ℕ} (h : x < 2 ^ 576) : mersCanon 521 x = x % p521 := by
  rw [params521_p]
  exact mersCanon_spec ((fold_le 521 1 h.le).trans_lt (by decide +kernel))

/-- STATUS: P-521: nine limbs in radix 2^58, each any 64-bit word, packed by even and odd limbs
and made canonical give the value modulo p (on values). -/
theorem canon58_spec {l0 l1 l2 l3 l4 l5 l6 l7 l8 : ℕ}
    (h : ∀ x ∈ [l0, l1, l2, l3, l4, l5, l6, l7, l8], x < 2 ^ 64) :
    canon58 l0 l1 l2 l3 l4 l5 l6 l7 l8
      = hornerN (2 ^ 58) [l0, l1, l2, l3, l4, l5, l6, l7, l8] % p521 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rw [canon58, packOr_eq, packOr_eq, Nat.shiftLeft_eq]
  · have e : hornerN (2 ^ 116) [l0, l2, l4, l6, l8] + hornerN (2 ^ 116) [l1, l3, l5, l7] * 2 ^ 58
        = hornerN (2 ^ 58) [l0, l1, l2, l3, l4, l5, l6, l7, l8] := by
      simp only [hornerN]; ring
    rw [e]
    apply mersCanon521
    have : (2 : ℕ) ^ 529 < 2 ^ 576 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    refine lt_trans ?_ this
    rw [show (2 : ℕ) ^ 529 = 2 ^ 58 * (2 ^ 58 * (2 ^ 58 * (2 ^ 58 * (2 ^ 58 * (2 ^ 58 *
      (2 ^ 58 * (2 ^ 58 * 2 ^ 65))))))) by decide +kernel]
    simp only [hornerN]; omega
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

/-- STATUS: P-521 with nine saturated words: the 18-word product of any two nine-word numbers,
folded at word 9 with the factor 2^55 and then at bit 521, is congruent to the product and below
2^521 + 2^111. -/
theorem fold521_saturated {a b : ℕ} (ha : a < 2 ^ 576) (hb : b < 2 ^ 576) :
    fold 521 1 (fold 576 (2 ^ 55) (a * b)) ≡ a * b [MOD p521] ∧
      fold 521 1 (fold 576 (2 ^ 55) (a * b)) < 2 ^ 521 + 2 ^ 111 := by
  rw [params521_p]
  refine ⟨(mers_fold_modEq _ _).trans (mers_fold_shift_modEq 521 55 _), ?_⟩
  have h : a * b ≤ (2 ^ 576 - 1) * (2 ^ 576 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  exact (fold_le _ _ (fold_le _ _ h)).trans_lt (by decide +kernel)

example : fold 5 1 (fold 5 1 (31 * 31)) = 31 := by decide
example : mersCanon 5 31 = 0 ∧ mersCanon 5 62 = 0 ∧ mersCanon 5 63 = 1 := by decide
example : canon58 (2 ^ 58 - 1) (2 ^ 58 - 1) (2 ^ 58 - 1) (2 ^ 58 - 1) (2 ^ 58 - 1) (2 ^ 58 - 1)
    (2 ^ 58 - 1) (2 ^ 58 - 1) (2 ^ 57 - 1) = 0 := by decide +kernel

end NistP.Limbs
