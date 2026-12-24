import ExactSeeds.Statement.Further
import Common.LowBits.Mean.Statement
/-! # The rate of a pass and the distance of a release, for usual keys under a random table

`Further.Close` takes the chance `p` that a stock pass signs as a premise on the key and the hash. Here the hash is a uniform table, and the key is any short one that is not
`LowBits.Unusual` with its matrix, which `LowBits.Rare` bounds by `2⁻²⁰⁴` for stock keys. The rate is the one that `Common.LowBits` proves for all such keys, about a tenth of
the true one, so the distance is `2⁻⁶⁷` in place of `2⁻⁷⁰`. Nothing is said of SHAKE256. -/
noncomputable section
namespace ExactSeeds.Further
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash)
open LowBits.Mean (tables)
open scoped BigOperators

/-- The tables under which a pass on the digest of `msg` signs with chance under 0.019. -/
def Slow (a : Rho × Mat) (s : Pair) (msg : Bytes) : Set (Bytes → Out) :=
  {H | ∃ mu, digest (fixedHash H) (.of a (image a.2 s)) msg = pure mu ∧ chance H a.2 s mu < 0.019}
/-- **A stock pass signs under each usual key,** at all tables but a set of measure `2⁻²⁵⁶`. -/
def UsualRate : Prop := ∀ (a : Rho × Mat) (s : Pair) (msg : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ LowBits.Unusual a s →
  tables (Slow a s msg) ≤ 1 / 2 ^ 256
/-- **Within `2⁻⁶⁷`, with no premise on the rate.** At the design's slots, a matrix that meets the premise on its terms and a usual key, the two distances of `Close` are
at most `2⁻⁶⁷` at all tables but a set of measure `2⁻²⁵⁶`. The set serves all named summands and all numbers of attempts. -/
def UsualClose : Prop := ∀ (f : ℕ) (carry : Bool) (a : Rho × Mat) (s : Pair) (msg : Bytes),
  let S : Setting := ⟨design, f, carry⟩
  size s.1 ≤ 4 → size s.2 ≤ 4 → Regular S.B a.2 → ¬ LowBits.Unusual a s →
  tables {H | ¬ ∀ mu (named : Vec 6 ℤ) n, digest (fixedHash H) (.of a (image a.2 s)) msg = pure mu → (∀ k, 0 ≤ named k ∧ named k ≤ f * 1023) →
    let stock := Stock.attempt (fixedHash H) 55 a.2 s mu
    statDist (given (law (single H S a.2 s mu named)) (· ≠ none)) (given (law stock) (· ≠ none)) ≤ 1 / 2 ^ 67 ∧
    statDist (law (signing (fixedHash H) S a.2 s mu named n none)) (law (firstSome stock n)) ≤ 1 / 2 ^ 67} ≤ 1 / 2 ^ 256
/-- **The sizes at the count of the margins.** Take `2⁶⁴` batches of up to 36 attempts at the design's slots, with gates for `f ≤ 12`. The factor is under 1.6, and under 1.52
for batches of 32. Over a uniform ExpandA the middle term has mean under `2⁻¹²⁷`. From `2⁶⁹` attempts on, the value of the term for a repeated `rnd` in `Statement.Whole`, which counts one
request for each attempt, lies between `2⁻¹¹⁸` and `2⁻¹¹⁷`. -/
def AtBatches : Prop := ∀ (f : ℕ) (carry : Bool) (N : ℕ), f ≤ 12 → N ≤ 36 * 2 ^ 64 →
  let S : Setting := ⟨design, f, carry⟩
  S.theta ^ N < 1.6 ∧ (N ≤ 32 * 2 ^ 64 → S.theta ^ N < 1.52) ∧ (𝔼 e : Rho → Mat, 𝔼 rho, min 1 (N * S.term (e rho))) ≤ 1 / 2 ^ 127 ∧
  (32 * 2 ^ 64 ≤ N → (1 : ℝ) / 2 ^ 118 ≤ (N + 2 ^ 38) ^ 2 / 2 ^ 256 ∧ ((N : ℝ) + 2 ^ 38) ^ 2 / 2 ^ 256 ≤ 1 / 2 ^ 117)
end ExactSeeds.Further
