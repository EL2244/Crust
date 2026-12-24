import Common.MLDSA
import Common.Dist
/-! # A key-free simulation needs many possible responses

The other signers compute the response `z = y + c s₁` from what they hold and from what the honest signer sends. If it
sends `ℓ` bits after the challenge, `z` lies in a set of at most `2^(ℓ+1)` points that they can name in advance
(`LowerBounds.Bytes.Exact.FewStrings`). A proof that simulates
accepted responses with no key needs their measure to be nearly the same for all values of the hidden key part `u`. A
small set has no room for that: each step of the walk `z ↦ z + c u` leaves it too often. The bound reads only the chance
that two sums of `ν` key parts are equal, and it holds for every distribution of the nonce that is independent of `u`
given the view. The nonce may depend on the challenge, and only that the challenge is not zero is used. A stronger form for
challenges that are independent of the nonce is not stated here. The limits of `LowerBounds.Bytes.Exact` on views hold here too. -/
noncomputable section
namespace LowerBounds.Bytes.Spectral
open Common Classical Finset
open scoped ENNReal
variable {V M G : Type} [AddCommGroup M] [AddCommGroup G]

/-- The sum of `ν` independent draws from `χ`. -/
def draws (χ : PMF M) (ν : ℕ) : PMF M := (each ν fun _ => χ).map fun u => ∑ j, u j
/-- The chance `κ_ν` that two independent sums of `ν` draws are equal. -/
def returns (χ : PMF M) (ν : ℕ) : ℝ≥0∞ :=
  ((draws χ ν).bind fun a => (draws χ ν).map (a, ·)).toOuterMeasure {x | x.1 = x.2}

/-- **The core.** The nonce has the distribution `μ`, the key part `u` has the distribution `χ`, and `c` is one to one. For
each `u` let `F u` be a part of the measure of `y + c u`, and let `S` be any measure that is free of `u`. On a finite set
`O`, the mean overlap of `F u` and `S` is small unless `O` is large. -/
def Core : Prop :=
  ∀ (M G : Type) [AddCommGroup M] [AddCommGroup G] (χ : PMF M) (c : M →+ G) (μ : PMF G) (F : M → G → ℝ≥0∞)
    (S : G → ℝ≥0∞) (O : Finset G) (ν : ℕ), Function.Injective c → (∀ u z, F u z ≤ μ (z - c u)) → (∀ z, S z ≠ ⊤) → 1 ≤ ν →
    mean χ (fun u => ∑ z ∈ O, min (F u z) (S z)) ^ (2 * ν) ≤ #O * returns χ ν * (∑ z ∈ O, S z) ^ ν

/-- One attempt. The view holds the challenge `c`, the known part `a` of the key, and the part of the coalition's state and
coins that its code reads on the way to the response, besides what is delivered after the challenge. It holds neither `t`,
nor `w`, nor earlier signatures, which would fix the key or the nonce. Given the view, the hidden key part `u` has the distribution
`key`, the nonce `y` has the distribution `nonce`, and the two are independent. The response is `y + base + act u`, where
`base = c a` and `act u = c u`. Given all these, the attempt passes with chance `pass`, and an event that contains the pass
has chance `keep`. A passing response lies in the set `outs`. -/
structure Attempt (V M G : Type) [AddCommGroup M] [AddCommGroup G] where
  view : PMF V
  key : V → PMF M
  nonce : V → PMF G
  base : V → G
  act : V → M →+ G
  pass : V → M → G → ℝ≥0∞
  keep : V → M → G → ℝ≥0∞
  outs : V → Finset G
  pass_le : ∀ v u y, pass v u y ≤ keep v u y
  keep_le : ∀ v u y, keep v u y ≤ 1
  lands : ∀ v u y, pass v u y ≠ 0 → y + base v + act v u ∈ outs v
variable (X : Attempt V M G)
/-- The chance `p` of a pass. -/
def Attempt.rate : ℝ≥0∞ := mean X.view fun v => mean (X.key v) fun u => mean (X.nonce v) (X.pass v u)
/-- The measure of the response on the larger event, given the view and the key part. -/
def Attempt.shown (v : V) (u : M) (z : G) : ℝ≥0∞ :=
  X.nonce v (z - X.base v - X.act v u) * X.keep v u (z - X.base v - X.act v u)
/-- The mean distance in `ℓ₁` between this measure and a simulation `sim` that reads the view and not the key part. -/
def Attempt.error (sim : V → G → ℝ≥0∞) : ℝ≥0∞ :=
  mean X.view fun v => mean (X.key v) fun u => ∑' z, ((X.shown v u z - sim v z) + (sim v z - X.shown v u z))

/-- **Key-free simulation with error.** Let `act` be one to one, let each set of outputs have at most `Ω` points, and let the error be at most
`ξ ≤ p`. Let the key part be drawn from `χ`, or from `χ` under a test that may read the view and passes with chance at
least `ϱ`, so that `ϱ · key ≤ χ`. Then `(ϱ (p - ξ))^(2ν) ≤ Ω κ_ν p^ν` for each `ν ≥ 1`. With no test, `key = χ` and
`ϱ = 1`. -/
def KeyFree : Prop :=
  ∀ (V M G : Type) [AddCommGroup M] [AddCommGroup G] (X : Attempt V M G) (χ : PMF M) (sim : V → G → ℝ≥0∞) (ϱ ξ : ℝ≥0∞)
    (Ω ν : ℕ), (∀ v, Function.Injective (X.act v)) → (∀ v u, ϱ * X.key v u ≤ χ u) → (∀ v, #(X.outs v) ≤ Ω) →
    X.error sim ≤ ξ → ξ ≤ X.rate → 1 ≤ ν → (ϱ * (X.rate - ξ)) ^ (2 * ν) ≤ Ω * returns χ ν * X.rate ^ ν

/-- An attempt of ML-DSA-65 over the integers: `act` is the product with a nonzero challenge, and the hidden key part is
uniform on `[-4, 4]` in each of its 1,280 coefficients, under a test that passes with chance at least `ϱ`. -/
def Stock (ϱ : ℝ≥0∞) (X : Attempt V (Vec 5 ℤ) (Vec 5 ℤ)) : Prop :=
  ∀ v, (∀ u, ϱ * X.key v u ≤ boxInt 5 (-4) 8 u) ∧ ∃ c ≠ 0, ∀ u, X.act v u = scale c u

/-- **The rows for ML-DSA-65.** With an error of at most `p / 100` and no test on the key, some set of outputs has at least
`2^8680` points if `p ≥ 1/5`, `2^8582` if `p ≥ 1/6` and `2^7342` if `p ≥ 2^(-10)`. Under a test of rate 0.99 it has `2^8570` points
if `p ≥ 1/6`. So all that is delivered after the challenge takes at least 1,085, 1,073, 918 and 1,072 bytes. -/
def Mldsa65 : Prop :=
  ∀ (V : Type) (X : Attempt V (Vec 5 ℤ) (Vec 5 ℤ)) (sim : V → Vec 5 ℤ → ℝ≥0∞) (Ω : ℕ), (∀ v, #(X.outs v) ≤ Ω) →
    100 * X.error sim ≤ X.rate →
    (Stock 1 X → (1 / 5 ≤ X.rate → 2 ^ 8680 ≤ Ω) ∧ (1 / 6 ≤ X.rate → 2 ^ 8582 ≤ Ω) ∧ (1 / 2 ^ 10 ≤ X.rate → 2 ^ 7342 ≤ Ω)) ∧
    (Stock (99 / 100) X → 1 / 6 ≤ X.rate → 2 ^ 8570 ≤ Ω)

end LowerBounds.Bytes.Spectral
