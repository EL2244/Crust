import Common.Smoothing.Proof.Compute
/-! # The program that bounds the share of score vectors under the bound

A polynomial is packed into one number, with 128 bits for each coefficient and the unit 2^-52. Products are rounded up in all coefficients at once. -/
namespace RimeCapped.Rows.Packed
open Common.Smoothing (force)

/-- The number with the digit 1 at each of the first n places. -/
def ones (n : ℕ) : ℕ := ((2 ^ 128) ^ n - 1) / (2 ^ 128 - 1)
/-- The product of a and b on the first n places, rounded up, where o = ones n. It fails if a digit reaches 2^53. -/
def mul (o a b : ℕ) (k : ℕ → Bool) : Bool :=
  force ((a * b + o * 2 ^ 52) >>> 52) fun m => force (m &&& o * (2 ^ 53 - 1)) fun lo => (m &&& o * (2 ^ 76 - 1) == lo) && k lo
/-- Squares i times. -/
def squares (o : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, k => k a
  | i + 1, a, k => mul o a a fun a => squares o i a k
/-- Multiplies by 1 + (r X)^(2^j) for each j < i, where r = ρ/2^24. -/
def spread (o ρ : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, k => k a
  | j + 1, a, k => force ((ρ ^ 2 ^ j * 2 ^ 52) >>> (24 * 2 ^ j) + 1) fun c =>
    decide (c < 2 ^ 52) && mul o a (2 ^ 52 + c * (2 ^ 128) ^ 2 ^ j) fun a => spread o ρ j a k
/-- The weight of the score s after the tilt, over the normaliser z/2^32. -/
def weight (ρ z s : ℕ) : ℕ := ρ ^ s * 2 ^ 84 / (2 ^ (24 * s) * z) + 1
/-- The test that at most the share 2^-14 of the vectors of 1,536 values below L has scores that sum to at most S. -/
def check (L : ℕ) (score : ℕ → ℕ) (S ρ z J : ℕ) : Bool :=
  decide (0 < ρ ∧ 0 < z ∧ S < 2 ^ J ∧ S < 2 ^ 18 ∧ ∑ b ∈ Finset.range L, weight ρ z (score b) < 2 ^ 53) &&
  force (ones (S + 1)) fun o => force (∑ b ∈ Finset.range L, weight ρ z (score b) * (2 ^ 128) ^ score b) fun f =>
    mul o f f fun g => mul o g f fun g => squares o 9 g fun g => spread o ρ J g fun g =>
      force (g / (2 ^ 128) ^ S % 2 ^ 128) fun d => decide (d * z ^ 1536 * 2 ^ 14 * (2 ^ 24) ^ S ≤ 2 ^ 52 * (L * 2 ^ 32) ^ 1536 * ρ ^ S)
end RimeCapped.Rows.Packed
