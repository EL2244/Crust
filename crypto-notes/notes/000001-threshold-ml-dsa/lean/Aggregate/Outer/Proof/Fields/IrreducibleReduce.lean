import Aggregate.Outer.Statement.BaseField
/-! # The product of words in K

This module defines `reduce128`, the reduction of a 128-bit carry-less product to one word. It proves that the
carry-less product of two words, followed by this reduction, is their product in the field K. This is the field
GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) of section 1 of specs/aggregate-proof-system.md, where bit i of a word is the
coefficient of X^i. -/

namespace Aggregate.Circuit

variable {R : Type*} [CommRing R] [CharP R 2]

theorem ev_split (x : R) (n k : ℕ) : ev x n = ev x (n % 2 ^ k) + x ^ k * ev x (n >>> k) := by
  rw [← ev_shiftLeft, ← ev_xor]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < k
  · have : ¬ i ≥ k := by omega
    simp [h, this]
  · have h' : i ≥ k := by omega
    have : k + (i - k) = i := by omega
    simp [h, h', this]

/-- Reduces `p`, read as a polynomial over GF(2) with bit i as the coefficient of X^i, modulo X^64 + X^4 + X^3 + X + 1,
and ignores the bits of `p` from 128 on. With `lo` and `hi` the low and high 64-bit words, `t` is the XOR of `hi` and
its right shifts by 63, 61 and 60, which correct for the bits that the left shifts push past bit 63. The result is the
XOR of `lo`, `t` and the left shifts of `t` by 1, 3 and 4, each cut to 64 bits. -/
def reduce128 (p : ℕ) : ℕ :=
  let lo := p % 2 ^ 64
  let hi := (p >>> 64) % 2 ^ 64
  let t := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ t ^^^ (t <<< 1) % 2 ^ 64 ^^^ (t <<< 3) % 2 ^ 64 ^^^ (t <<< 4) % 2 ^ 64

theorem top_bits (hi s : ℕ) (h : hi < 2 ^ 64) (hs : s ≤ 4) :
    ((hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)) <<< s) >>> 64 = hi >>> (64 - s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have z : ∀ j, 64 ≤ j → hi.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [z (63 + (64 + i - s)) (by omega), z (61 + (64 + i - s)) (by omega),
    z (60 + (64 + i - s)) (by omega), show 64 + i - s = 64 - s + i by omega]
  have : 64 + i ≥ s := by omega
  simp [this]

theorem ev_reduce128 (x : R) (hx : ev x fKn = 0) (p : ℕ) (hp : p < 2 ^ 128) :
    ev x (reduce128 p) = ev x p := by
  have hhi : p >>> 64 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by norm_num)]
    calc p < 2 ^ 128 := hp
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [ev_fKn] at hx
  have e0 := ev_split x p 64
  unfold reduce128
  simp only [Nat.mod_eq_of_lt hhi]
  generalize p >>> 64 = hi at hhi e0 ⊢
  have e1 := ev_split x ((hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)) <<< 1) 64
  have e3 := ev_split x ((hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)) <<< 3) 64
  have e4 := ev_split x ((hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)) <<< 4) 64
  rw [top_bits hi _ hhi (by norm_num), ev_shiftLeft] at e1 e3 e4
  simp only [ev_xor] at e1 e3 e4 ⊢
  rw [e0]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  simp only [show 64 - 1 = 63 by norm_num, show 64 - 3 = 61 by norm_num,
    show 64 - 4 = 60 by norm_num] at e1 e3 e4
  linear_combination -e1 - e3 - e4 +
    (ev x hi + ev x (hi >>> 63) + ev x (hi >>> 61) + ev x (hi >>> 60)) * hx -
    x ^ 64 * (ev x hi + ev x (hi >>> 63) + ev x (hi >>> 61) + ev x (hi >>> 60)) * h2

theorem reduce128_lt (p : ℕ) : reduce128 p < 2 ^ 64 := by
  have h : ∀ n, n % 2 ^ 64 < 2 ^ 64 := fun n => Nat.mod_lt _ (by norm_num)
  have hs : ∀ n k, n < 2 ^ 64 → n >>> k < 2 ^ 64 := fun n k hn =>
    lt_of_le_of_lt (Nat.shiftRight_le n k) hn
  unfold reduce128
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h _)
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (h _) (hs _ _ (h _))) (hs _ _ (h _)))
      (hs _ _ (h _)))) (h _)) (h _)) (h _)

theorem clmul_lt : ∀ (fuel a b acc m : ℕ), a < 2 ^ m → acc < 2 ^ (m + fuel) →
    clmul fuel a b acc < 2 ^ (m + fuel)
  | 0, _, _, _, _, _, h => by simpa [clmul] using h
  | fuel + 1, a, b, acc, m, ha, h => by
    rw [clmul, show m + (fuel + 1) = (m + 1) + fuel by omega]
    refine clmul_lt fuel _ _ _ (m + 1) (by rw [pow_succ]; omega) ?_
    rw [show m + (fuel + 1) = (m + 1) + fuel by omega] at h
    split_ifs
    · exact Nat.xor_lt_two_pow h
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · exact h

theorem kmul_correct (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ev xK (reduce128 (clmul 64 a b 0)) = ev xK a * ev xK b ∧
      reduce128 (clmul 64 a b 0) < 2 ^ 64 := by
  refine ⟨?_, reduce128_lt _⟩
  rw [ev_reduce128 xK ev_xK _ (clmul_lt 64 a b 0 64 ha (by norm_num)), ev_clmul xK 64 a b 0 hb]
  simp

end Aggregate.Circuit
