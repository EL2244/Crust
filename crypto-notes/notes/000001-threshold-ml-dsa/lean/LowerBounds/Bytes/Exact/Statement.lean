import Common.Dist
import Common.MLDSA
/-! # An exact simulation with no key needs many possible responses

The other signers compute the response `z = y + c s₁` from what they hold and from what the honest signer sends. If it sends
few bits, then `z` lies in a small set of points that they can name in advance. A simulator with no key draws `z` from one
measure that must fit each key. So each shift of that measure by `c u`, for each possible hidden part `u` of the key, lies
under the distribution of the nonce. A small set grows much under such shifts, and this bounds the chance of a pass.

The class is that of exact tests, such as the stock signer's test on `z`. Tests with an error, such as those on Gaussian
nonces, fall under `LowerBounds.Bytes.Spectral`. The claims use only that the challenge is not zero, and the nonce may depend on
it. The bound is shown to be tight for the challenge 1. The hidden part does not read the view, and a key test that caps
the norm leaves only the rows for `D = 2`. Designs whose code reads `t` or `w` on the way to `z`, or whose state fixes the key or
the nonce, lie outside. Several honest signers count in sum, and an oracle that is read at points that depend on the
message lies in the view. -/
noncomputable section
namespace LowerBounds.Bytes.Exact
open Common Finset
open scoped ENNReal Pointwise

/-- The points of `ℤ^n` with all coordinates in `[0, D]`. -/
def box (n D : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc 0 (D : ℤ)

/-- **A Brunn-Minkowski inequality on the grid.** Adding a box of side `D` to a set of at most `ρ^n` points multiplies its size
by `(1 + D/ρ)^n` or more. A cube of side `ρ` meets the bound. -/
def GridSum : Prop :=
  ∀ (n D : ℕ) (X : Finset (Fin n → ℤ)) (ρ : ℝ), 0 < ρ → (#X : ℝ) ≤ ρ ^ n → #X * (1 + D / ρ) ^ n ≤ #(X + box n D)

/-- One attempt. The view holds the challenge and the part of the coalition's data that its code reads on the way to the
response, besides what is delivered after the challenge. It holds neither `t`, nor `w`, nor earlier signatures, which would
fix the key or the nonce. The key part is
`known v + u`, where `u` is drawn from `hidden` apart from the view, and the nonce is drawn apart from `u`. `times v` is the
product with the challenge. `passes` and `event` are the chances, given view, `u` and nonce, that the attempt passes and that
a wider event holds, which leaves out tests that read the public key. `outs v` holds the outputs that the coalition's code
can reach from the view. -/
structure Attempt (View : Type) (n : ℕ) where
  view : PMF View
  times : View → (Fin n → ℤ) → Fin n → ℤ
  known : View → Fin n → ℤ
  hidden : PMF (Fin n → ℤ)
  nonce : View → PMF (Fin n → ℤ)
  passes : View → (Fin n → ℤ) → (Fin n → ℤ) → ℝ≥0∞
  event : View → (Fin n → ℤ) → (Fin n → ℤ) → ℝ≥0∞
  outs : View → Finset (Fin n → ℤ)

namespace Attempt
variable {View : Type} {n : ℕ} (A : Attempt View n)
/-- The shift `c s₁` from the nonce to the response. -/
def shift (v : View) (u : Fin n → ℤ) : Fin n → ℤ := A.times v (A.known v + u)
/-- The chance that the attempt passes. -/
def rate : ℝ≥0∞ := mean A.view fun v => mean A.hidden fun u => mean (A.nonce v) (A.passes v u)
/-- The measure of the response on the wider event, given the view and the hidden part. -/
def measure (v : View) (u z : Fin n → ℤ) : ℝ≥0∞ := A.nonce v (z - A.shift v u) * A.event v u (z - A.shift v u)
/-- The event holds the pass, and on a pass the response is one of at most `Ω` points that the view fixes. If the response
is a function of the view and of at most `ℓ` bits, all deliveries after the challenge counted, `FewStrings` gives `Ω = 2^(ℓ+1)`. -/
structure Sound (Ω : ℕ) : Prop where
  inside : ∀ v u y, A.passes v u y ≤ A.event v u y ∧ A.event v u y ≤ 1
  lands : ∀ v u y, A.passes v u y ≠ 0 → y + A.shift v u ∈ A.outs v
  few : ∀ v, #(A.outs v) ≤ Ω
/-- An exact simulation with no key: the measure of the response does not depend on the hidden part. -/
def KeyFree : Prop :=
  ∃ G : View → (Fin n → ℤ) → ℝ≥0∞, ∀ v ∈ A.view.support, ∀ u ∈ A.hidden.support, A.measure v u = G v
/-- The hidden part can take each value in some box of `D + 1` consecutive integers on each side. -/
def HoldsBox (D : ℕ) : Prop := ∃ corner, ∀ w ∈ box n D, corner + w ∈ A.hidden.support
end Attempt

/-- The values of a function on strings of at most `ℓ` bits lie in a set of at most `2^(ℓ+1)` points. -/
def FewStrings : Prop :=
  ∀ (α : Type) (ℓ : ℕ) (out : List Bool → α), ∃ S : Finset α, #S ≤ 2 ^ (ℓ + 1) ∧ ∀ x, x.length ≤ ℓ → out x ∈ S

/-- **Exact simulation.** If the product with the challenge is additive and one to one, the chance `p` of a pass obeys
`1/p ≥ (1 + D/ρ)^n` for each `ρ` with `Ω ≤ ρ^n`, such as `ρ = Ω^(1/n)`. -/
def ExactBound : Prop :=
  ∀ (View : Type) (n : ℕ) (A : Attempt View n) (Ω D : ℕ) (ρ : ℝ), (∀ v x y, A.times v (x + y) = A.times v x + A.times v y) →
    (∀ v, Function.Injective (A.times v)) → A.Sound Ω → A.KeyFree → A.HoldsBox D → 0 < ρ → (Ω : ℝ) ≤ ρ ^ n →
    A.rate.toReal * (1 + D / ρ) ^ n ≤ 1

/-- **At ML-DSA-65.** The response has 1,280 coefficients, and the challenge is any nonzero integer polynomial. In each row
`(D, bytes, k)`, if the hidden part can take each point of a box with `D + 1` values a side (`[-4, 4]` for `D = 8`, `[-1, 1]` for `D = 2`)
and all that is delivered after the challenge has at most `bytes` bytes, then an attempt passes with chance under `1/k`. The stock
signer passes with chance 0.195, so the row for `k = 6` is its row when its key is uniform. -/
def Mldsa65 : Prop :=
  ∀ (View : Type) (A : Attempt View (5 * 256)) (c : View → Fin 256 → ℤ), (∀ v, c v ≠ 0 ∧ A.times v = scale (n := 5) (c v)) →
    A.KeyFree → ∀ r ∈ ([(8, 2215, 2), (8, 2021, 5), (8, 1996, 6), (8, 1683, 2 ^ 10), (8, 1523, 2 ^ 20),
      (2, 1895, 2), (2, 1701, 5), (2, 1363, 2 ^ 10), (2, 1203, 2 ^ 20)] : List (ℕ × ℕ × ℕ)),
    A.HoldsBox r.1 → A.Sound (2 ^ (8 * r.2.1 + 1)) → A.rate.toReal < 1 / r.2.2

end LowerBounds.Bytes.Exact
