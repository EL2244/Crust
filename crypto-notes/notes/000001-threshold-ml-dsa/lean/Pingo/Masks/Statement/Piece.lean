import Pingo.Statement.Basic

/-! # Pingo, integer masks: a piece, and the cost of a shift

An entry of a proof is an integer. Its owner sends it under a mask that is a sum of *pieces* over the integers, and each
piece is read from a stream of bits. With the step `W = 2^k`, a piece is `W (β - 17) + u₁ + u₂ + 1`, where `β` counts the
ones among 32 bits and `u₁, u₂` are numbers of `k` bits. A piece is bounded for every stream, so that no equation on
entries can wrap modulo the prime, and it hides a shift `D` that is small against `W` at a cost of order `D²/W²` in Rényi
divergence. A shifted piece can leave the range of a piece, so it is compared with a majorant `bar` that puts a little
mass there.

**Model.** A stream is a string of bits, and a uniform stream has independent fair bits up to a length (`fair`). The step is
a power of two, as in the protocol, where an entry of size `m` has `k = m + 43`. The ends of the range are `± 17 W`, where
the mass of a piece is zero. The claims have no premise beyond the ranges of `k`, `D` and the order. Later reductions draw
from the majorant, and an exact draw counts as one step. `Mixture` gives its form: a piece, or with a chance under `2^-87.99`
a point near an end. -/
noncomputable section
namespace Pingo.Masks
open Common Finset Function Classical
open scoped ENNReal

/-- A stream, as a string of bits. -/
abbrev Stream := ℕ → Bool

/-- The count of ones among the `n` bits from position `o` on. -/
def ones (st : Stream) (o n : ℕ) : ℕ := ∑ i ∈ range n, (st (o + i)).toNat

/-- The number that the `n` bits from position `o` on write, low bit first. -/
def number (st : Stream) (o n : ℕ) : ℕ := ∑ i ∈ range n, (st (o + i)).toNat * 2 ^ i

/-- The piece of step `W = 2^k` that begins at position `o`: 32 bits for `β`, then `k` bits each for `u₁` and `u₂`. -/
def read (k : ℕ) (st : Stream) (o : ℕ) : ℤ :=
  2 ^ k * (ones st o 32 - 17) + number st (o + 32) k + number st (o + 32 + k) k + 1

/-- The number of bits that a piece of step `2^k` takes. -/
def width (k : ℕ) : ℕ := 32 + 2 * k

/-- A string of `n` bits as a stream, filled up with zeros. -/
def fill {n : ℕ} (b : Fin n → Bool) : Stream := fun i => if h : i < n then b ⟨i, h⟩ else false

/-- A stream whose first `n` bits are fair and independent. -/
def fair (n : ℕ) : PMF Stream := fill <$> unif (Fin n → Bool)

/-- `p`, the distribution of a piece of step `2^k`. -/
def piece (k : ℕ) : PMF ℤ := (read k · 0) <$> fair (width k)

/-- `|D| ≤ D₀ = 2^-39 W`. For an entry of size `m` this is `|D| ≤ 2^(m + 4)`. -/
def Near (k : ℕ) (D : ℤ) : Prop := 2 ^ 39 * |D| ≤ 2 ^ k

/-- The point `s` lies at least `2^-28 W` inside both ends of the range. -/
def Inside (k : ℕ) (s : ℤ) : Prop := 2 ^ k ≤ 2 ^ 28 * (17 * 2 ^ k - |s|)

/-- The weights of the majorant: `p(s)` well inside the range, and elsewhere the largest `p(s - D')` over `|D'| ≤ D₀`. -/
def weight (k : ℕ) (s : ℤ) : ℝ≥0∞ := if Inside k s then piece k s else ⨆ D' : {D' // Near k D'}, piece k (s - D')

/-- The majorant, with masses in proportion to the weights. `Majorant` shows that the second case does not occur from
`k = 43` on. -/
def bar (k : ℕ) : PMF ℤ :=
  if h : tsum (weight k) ≠ 0 ∧ tsum (weight k) ≠ ⊤ then .normalize (weight k) h.1 h.2 else pure 0

/-- The distribution of `D` plus a draw from `p`. -/
def shift (D : ℤ) (p : PMF ℤ) : PMF ℤ := (D + ·) <$> p

/-- The binomial masses `P_β`. -/
def binom (β : ℕ) : ℝ := (32 : ℕ).choose β / 2 ^ 32

/-- The constant `J`, the cost of a shift by one step in the binomial distribution. -/
def J : ℝ := ∑ β ∈ range 32, (binom (β + 1) - binom β) * Real.log (binom (β + 1) / binom β)

/-- `W` times the mass of a piece at the knot `W (c - 17)`: zero at the end `c = 0`, then `P_0, .., P_32`, and zero from the
other end `c = 34` on. -/
def knot : ℕ → ℝ
  | 0 => 0
  | c + 1 => binom c

/-- **A piece is bounded**, whatever the stream is. -/
def Range : Prop := ∀ k st o, |read k st o| < 17 * 2 ^ k

/-- **The masses are linear between knots** that lie `W` apart, and zero from the ends on. -/
def Linear : Prop := ∀ k : ℕ,
  (∀ c x : ℕ, x ≤ 2 ^ k →
    (piece k (2 ^ k * (c - 17) + x)).toReal = (knot c * (2 ^ k - x) + knot (c + 1) * x) / 4 ^ k) ∧
  ∀ s : ℤ, 17 * 2 ^ k ≤ |s| → piece k s = 0

/-- **The deviation is `2.86 W`.** A piece is symmetric about zero with the variance `(49 W² - 1)/6`, and it is subgaussian
with the proxy `49 W²/6`. The root of `49/6` is `2.8577..`. -/
def Deviation : Prop := ∀ k : ℕ, (∀ s, piece k (-s) = piece k s) ∧
  mean (piece k) (fun s => .ofReal (s ^ 2)) = .ofReal ((49 * 4 ^ k - 1) / 6) ∧
  ∀ t : ℝ, mean (piece k) (fun s => .ofReal (Real.exp (t * s))) ≤ .ofReal (Real.exp (t ^ 2 * (49 * 4 ^ k / 6) / 2))

/-- **The normaliser of the majorant** lies in `[1, 1 + 2^-87.99]`, and the masses are the weights divided by it. -/
def Majorant : Prop := ∀ k : ℕ, 43 ≤ k →
  1 ≤ tsum (weight k) ∧ tsum (weight k) ≤ .ofReal (1 + 2 ^ (-87.99 : ℝ)) ∧ ∀ s, bar k s = weight k s / tsum (weight k)

/-- **The majorant in closed form.** Each weight is the mass of a piece plus an excess, which is zero well inside the range
and `min(D₀, 17 W + D₀ - |s|)/(2^32 W²)`, or zero if this is negative, elsewhere. -/
def Mixture : Prop := ∀ (k : ℕ) (s : ℤ), 43 ≤ k → weight k s = piece k s +
  .ofReal (if Inside k s then 0 else max 0 (min (2 ^ k / 2 ^ 39) (17 * 2 ^ k + 2 ^ k / 2 ^ 39 - |(s : ℝ)|)) / (2 ^ 32 * 4 ^ k))

/-- **A piece has this distribution at each position** of a uniform stream that is long enough. -/
def Anywhere : Prop := ∀ L k o, o + width k ≤ L → (read k · o) <$> fair L = piece k

/-- **The value of `J`**: its inverse rounds to `7.988`, and `J` is below `1/7.988`. -/
def JValue : Prop := 1 / 7.9885 < J ∧ J < 1 / 7.988

/-- **Lemma 3.** The moment of order `a` of a shifted piece against the majorant. -/
def Moment : Prop := ∀ (k : ℕ) (D : ℤ) (a : ℝ), 43 ≤ k → Near k D → 2 ≤ a → a ≤ 2 ^ 12 →
  renyi a (shift D (piece k)) (bar k) ≤ .ofReal (Real.exp (a * 2 ^ (-86.9 : ℝ) + 0.51 * a ^ 2 * J * D ^ 2 / 4 ^ k))

/-- **Two hidden pieces share the shift.** The halves `⌊D/2⌋` and `D - ⌊D/2⌋` differ by at most 1, their squares sum to at
most `(D² + 1)/2`, and the moment of `D` plus two pieces against two draws from the majorant pays for this sum. -/
def Split : Prop :=
  (∀ D : ℤ, |D - D / 2 - D / 2| ≤ 1 ∧ 2 * ((D / 2) ^ 2 + (D - D / 2) ^ 2) ≤ D ^ 2 + 1) ∧
  ∀ (k : ℕ) (D : ℤ) (a : ℝ), 43 ≤ k → Near k D → 2 ≤ a → a ≤ 2 ^ 12 →
    renyi a (shift D (conv (piece k) (piece k))) (conv (bar k) (bar k)) ≤
      .ofReal (Real.exp (2 * a * 2 ^ (-86.9 : ℝ) + 0.51 * a ^ 2 * J * ((D ^ 2 + 1) / 2) / 4 ^ k))

end Pingo.Masks
