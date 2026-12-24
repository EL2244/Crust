import Common.Basic
/-! # Rounding a sum of three pieces

A secret point of `ℤ/kq` is the sum of three pieces, and each piece is known to two of three parties. Each holder maps
its piece to an integer index with no interaction, and the rounding is the top bits of the sum of the three indices plus
one. A party that knows two pieces learns from them nothing about the rounding, and of what the rounding leaves only a range of `q` values that starts within one cell of zero:
as the third piece runs over `ℤ/kq`, the rounding and the remainder run once over all pairs (`Covers`). This is all that
the signer reads of the rounding. -/
noncomputable section
namespace Nunatak
open Common

/-- The index `⌊2^b X/q⌋` of a point `X` of `ℤ/kq`, read in `[0, kq)`. -/
def index (k b : ℕ) (x : ZMod (k * q)) : ℕ := 2 ^ b * x.val / q
/-- The rounding of a sum of three pieces: `⌊(I(X₁) + I(X₂) + I(X₃) + 1)/2^b⌋` modulo `k`. -/
def rnd (k b : ℕ) (x1 x2 x3 : ZMod (k * q)) : ZMod k :=
  (((index k b x1 + index k b x2 + index k b x3 + 1) / 2 ^ b : ℕ) : ZMod k)
/-- The remainder `X - q g` of the sum `X` of the three pieces, where `g` is their rounding. -/
def rem (k b : ℕ) (x1 x2 x3 : ZMod (k * q)) : ZMod (k * q) :=
  x1 + x2 + x3 - (q : ZMod (k * q)) * ((rnd k b x1 x2 x3).val : ZMod (k * q))
/-- The representative of `v` in `[a, a + kq)`. -/
def repFrom (k : ℕ) (a : ℤ) (v : ZMod (k * q)) : ℤ := a + (v - (a : ZMod (k * q))).val
/-- The cell size `⌈q/2^b⌉`. -/
def cell (b : ℕ) : ℕ := (q + 2 ^ b - 1) / 2 ^ b

/-- **Complementary coverage** (Lemma 1). Fix two pieces. There is an integer `a₀` within one cell of zero such that the
remainder always has a representative in `[a₀, a₀ + q)`, and as the third piece runs over `ℤ/kq`, the rounding and that
representative take each value of `ℤ/k × [a₀, a₀ + q)` exactly once. It is stated for the two sizes that the signer uses,
`k = 8` for the nonce and `k = 16` for `w₁`; the proof of Lemma 1 in proofs/nunatak.md holds for every positive `k`. -/
def Covers : Prop := ∀ (k b : ℕ) (x1 x2 : ZMod (k * q)), (k = 8 ∨ k = 16) → 1 ≤ b → 2 ^ b < q →
  ∃ a0 : ℤ, -(cell b : ℤ) ≤ a0 ∧ a0 ≤ cell b ∧ (∀ x, repFrom k a0 (rem k b x1 x2 x) < a0 + q) ∧
    ∀ (g : ZMod k) (N : ℤ), a0 ≤ N → N < a0 + q → ∃! x, rnd k b x1 x2 x = g ∧ repFrom k a0 (rem k b x1 x2 x) = N
end Nunatak
