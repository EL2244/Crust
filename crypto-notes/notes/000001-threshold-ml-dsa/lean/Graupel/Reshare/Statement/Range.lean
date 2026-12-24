import Graupel.Statement.Rings
/-! # Graupel's resharing: one vector against forty vectors of weights

When the opening key moves to a new committee, each new party publishes a list of forty values, and the values at 0 of
these lists must be small. This file bounds the chance that such a test passes on a fixed vector `w` of values modulo
`Q`. The vector is no share, and no party tests the values dealt to it. In the use (ZeroRows), `w` holds the
coefficients of e + c1 (x' - x) over the three encryptions of zero, where x is the opening key, x' is the value at 0
of the polynomial through t of the honest shares, c1 are the uniform halves and e the errors. The added value is the
value at 0 of the polynomial through the blinds of these t parties. The exact test is used on c1 y, where y is a
further honest share less the value at its point of the polynomial through the t shares.

Each weight is uniform on [-128, 128), all weights are independent, and `w` is fixed before any weight is drawn. It
passes test `l` if its weighted sum with weight vector `l`, plus the added value, has a centred value smaller than
2^85 in size. The added value of test `l` may depend on the earlier weight vectors, but it is fixed before vector `l`
is drawn.

We call `w` nearly short if some multiplier d from 1 to 64 makes every centred value of d w smaller than 2^92. A
nearly short vector need not be small: (Q - 1)/2 is one, and it passes forty tests with chance at least 2^-40
(Witness/LimitsSpec). So this test alone is no range proof. ZeroRows closes that case by three premises: the errors
are short, and the halves are spread and not bad.

The claims. Let `Q` be at least 2^115, and let `w` not be nearly short. Then `w` passes one test with chance at most
65/4096, and all forty with chance at most (65/4096)^40, which is under 2^-239. An exact test asks that the weighted
sum plus the added value be zero. If every prime factor of `Q` exceeds 256, a nonzero vector passes one exact test
with chance at most 2^-8 and forty with chance at most 2^-320. The modulus of the opening key meets both premises.

Each bound is for one draw of exactly uniform weights. The protocol derives the weights from a hash, which the games
model as a random oracle. Each further draw that a classical adversary tries adds the bound once more (Sound). For
calls in superposition the loss grows as depth times calls (QuantumTrueShares in Statement/Resharing). -/
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open Common (unif each)
open scoped ENNReal
variable {α : Type} {Q n : ℕ}

/-- The chance of the event `E` under `p`. -/
def chance (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}
/-- One weight, uniform on the integers from -128 to 127. -/
def weight : PMF ℤ := (fun k : Fin 256 => (k.val : ℤ) - 128) <$> unif (Fin 256)
/-- A vector of `n` independent weights. -/
def weights (n : ℕ) : PMF (Fin n → ℤ) := each n fun _ => weight
/-- Forty independent vectors of weights. -/
def vectors (n : ℕ) : PMF (Fin 40 → Fin n → ℤ) := each 40 fun _ => weights n
/-- The centred value of `x` is smaller than `B` in size. -/
def Under (B : ℕ) (x : ZMod Q) : Prop := x.valMinAbs.natAbs < B
/-- The weighted sum of `w` with the weights `rho`. -/
def inner (rho : Fin n → ℤ) (w : Fin n → ZMod Q) : ZMod Q := ∑ k, (rho k : ZMod Q) * w k
/-- Some multiplier d from 1 to `cap` makes every entry of d w smaller than 2^92. The entries of `w` itself may be large. -/
def NearlyShortUpTo (cap : ℕ) (w : Fin n → ZMod Q) : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ cap ∧ ∀ k, Under (2 ^ 92) ((d : ZMod Q) * w k)
/-- Some multiple of `w` by 1 to 64 has all entries under 2^92. -/
abbrev NearlyShort (w : Fin n → ZMod Q) : Prop := NearlyShortUpTo 64 w
/-- One range test: the weighted sum plus the added value `beta` is under 2^85. -/
def Passes (w : Fin n → ZMod Q) (beta : ZMod Q) (rho : Fin n → ℤ) : Prop := Under (2 ^ 85) (inner rho w + beta)
/-- One exact test: the weighted sum plus the added value is zero. -/
def Vanishes (w : Fin n → ZMod Q) (beta : ZMod Q) (rho : Fin n → ℤ) : Prop := inner rho w + beta = 0
/-- The added values of forty tests, as functions of all weight vectors. -/
abbrev Betas (Q n : ℕ) := Fin 40 → (Fin 40 → Fin n → ℤ) → ZMod Q
/-- The added value of each test reads the earlier weight vectors alone. -/
def Earlier (beta : Betas Q n) : Prop := ∀ l rho rho', (∀ l' < l, rho l' = rho' l') → beta l rho = beta l rho'
/-- All forty range tests pass. -/
def PassesAll (w : Fin n → ZMod Q) (beta : Betas Q n) (rho : Fin 40 → Fin n → ℤ) : Prop :=
  ∀ l, Passes w (beta l rho) (rho l)
/-- All forty exact tests pass. -/
def VanishesAll (w : Fin n → ZMod Q) (beta : Betas Q n) (rho : Fin 40 → Fin n → ℤ) : Prop :=
  ∀ l, Vanishes w (beta l rho) (rho l)
/-- Every prime factor of `Q` exceeds 256. -/
def Rough (Q : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ Q → 256 < p

/-- For each modulus of 2^115 or more, a vector with no small multiple by 1 to `cap` passes one range test with chance at
most `c`. -/
def RangeAt (cap : ℕ) (c : ℝ≥0∞) : Prop := ∀ (Q : ℕ), 2 ^ 115 ≤ Q → ∀ (n : ℕ) (w : Fin n → ZMod Q) (beta : ZMod Q),
  NearlyShortUpTo cap w ∨ chance (weights n) (Passes w beta) ≤ c
/-- One range test passes with chance at most 65/4096, about 2^-5.978, on a vector that is not nearly short. The second
part is a weaker figure, which follows from the first. -/
def OneVector : Prop := RangeAt 64 (65 / 4096) ∧ RangeAt 64 (2 ^ (-5.839 : ℝ))
/-- For each modulus of 2^115 or more, and added values that read earlier weight vectors alone, forty range tests pass
with chance at most (65/4096)^40, which is under 2^-239, on a vector that is not nearly short. The last comparison is
with a weaker figure that other proofs quote. -/
def Forty : Prop := (∀ (Q : ℕ), 2 ^ 115 ≤ Q → ∀ (n : ℕ) (w : Fin n → ZMod Q) (beta : Betas Q n), Earlier beta →
    NearlyShort w ∨ chance (vectors n) (PassesAll w beta) ≤ (65 / 4096) ^ 40) ∧
  ((65 / 4096 : ℝ≥0∞) ^ 40 ≤ 2 ^ (-239 : ℝ) ∧ (2 : ℝ≥0∞) ^ (-239 : ℝ) ≤ 2 ^ (-233.5 : ℝ))
/-- If every prime factor of `Q` exceeds 256, a nonzero vector passes one exact test with chance at most 2^-8, and forty
with chance at most 2^-320 when each added value reads earlier weight vectors alone. -/
def Exact : Prop := ∀ (Q : ℕ), Rough Q → ∀ (n : ℕ) (w : Fin n → ZMod Q), w ≠ 0 →
  (∀ beta, chance (weights n) (Vanishes w beta) ≤ 2 ^ (-8 : ℝ)) ∧
  ∀ beta : Betas Q n, Earlier beta → chance (vectors n) (VanishesAll w beta) ≤ 2 ^ (-320 : ℝ)
/-- The modulus of the opening key is at least 2^115, it is a product of six distinct primes above 256, and it has 166.8
bits. -/
def Modulus : Prop := 2 ^ 115 ≤ Graupel.Q ∧ Rough Graupel.Q ∧ (∀ i, (primes i).Prime) ∧ Function.Injective primes ∧
  (2 : ℝ) ^ (166.8 : ℝ) ≤ Graupel.Q ∧ (Graupel.Q : ℝ) ≤ 2 ^ (166.82 : ℝ)

end Graupel.Reshare.Range
