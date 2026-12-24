import LowerBounds.Copies.Statement.Filtered
/-! # A test on the challenge, for a wide key

`RefusingAt17Of25` takes a block `s₂` of size at most 68, a sum of stock parts. A design that refuses rare challenges under a
cap has a wider key: among 25 makers of deviation 40 each, the block has deviation about 200. Up to the size 1,024 the
count is `2^28`. -/
noncomputable section
namespace LowerBounds.Copies.Refusing
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal

/-- **Any number of processes.** Take a block `s₂` of size at most 1,024, honest nonce pieces of root mean square at most 6,000
and size at most 48,000, even challenges, and a test that respects the ring and accepts at least 99% of them. If the counts
`X i` of answered attempts sum to `2^28` or more, the rounded mean is `s₂` with chance at least 15/16, less the chances that
process `i` gives fewer than `X i` responses alone. -/
def Wide : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (n : ℕ) (S : Capped Ω K ι St In Out 6) (ok : Set Poly)
    (h : ∃ c ∈ ok, c ∈ S.chal.support) (π : Worlds ι W) (A : K → W → List (Option (Seen Out 6)) → In) (quiet : In)
    (X : ι → ℕ), S.Short (6000 ^ 2) 1024 48000 → Even S.chal 49 → Respects ok →
    0.99 ≤ (S.chal.toOuterMeasure ok).toReal → 2 ^ 28 ≤ ∑ i, X i →
    15 / 16 ≤ (S.recode ok h).win π A n (average 49) (2 ^ 28) +
      ∑ i, ((S.recode ok h).lone π A quiet n i).toOuterMeasure {x | x < X i}

end LowerBounds.Copies.Refusing
