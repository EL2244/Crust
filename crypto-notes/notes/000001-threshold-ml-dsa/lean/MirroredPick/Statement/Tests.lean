import Common.Dist
import MirroredPick.Statement.Forms
/-! # The mirrored pick: what the tests of a step show

A *step* tests one boundary on a *kit* of values that were shared ahead. The steps of the first level lie in the *front* of
the nonce and hold its sign `σ`. Later steps lie in a *search* and hold a fresh sign `σ'`, which the *link* joins to `σ` by
the openings `σ - r` and `σ σ'`.

A step opens `y_j = t_j F_j` for the forms of its public `τ`. This file states what these tests show, and that their public count gives the top bit of
`v_hi - ρ_hi` plus `[σ = -1]`.

* `Tests` gives the distribution of the tests of one step.
* `Shown` says that all tests of a nonce and the openings of the link read the secrets through the verdicts alone.

**Model.** The top `n` bits `v_hi` of an opening and `ρ_hi` of its mask are fixed. The kit sets the top bit of `ρ_hi` to
`(1 + η σ')/2` for a fresh sign `η`, so `η` is read back from this bit and `σ'`, and its freshness enters by `Masks` in the file
`View`. All openings are true, so the masks of the covers are zero. The steps are those on one path.

**Left out.** That kits hold true bits and signs, fresh uniform multipliers and exact products, the openings of the weights, the sums under `φ`, and all that a
nonce shows beside a false report. -/
noncomputable section
namespace MirroredPick
open Classical Finset Common
open scoped ENNReal

/-- The top bit of `v - ρ` modulo `2^n` is 0. -/
def TopZero (n v ρ : ℕ) : Prop := ((v : ℤ) - ρ) % 2 ^ n < 2 ^ (n - 1)

/-- The verdict *above*: the top bit is 0 under the sign `σ = 1`, and 1 under `σ = -1`. -/
def Above (n v ρ : ℕ) (σ : ℤˣ) : Prop := TopZero n v ρ ↔ σ = 1

/-- The products `t_j F_j`. The multipliers `t₁, …, t_(g-1)` and `s` are uniform, and `t_g = t₁ ⋯ t_(g-1) s² (2 + η)`. -/
def products (F : List (ZMod P)) (η : ℤˣ) : PMF (List (ZMod P)) := do
  let t ← unif (Fin (F.length - 1) → ZMod P)
  let s ← unif (ZMod P)
  pure (List.zipWith (· * ·) (List.ofFn t ++ [(∏ j, t j) * s ^ 2 * (2 + (η : ℤ))]) F)

/-- The tests of a step whose kit holds the sign `σ'`: the forms of `τ = v mod 2^(n-1)` on the bits under the top bit of `ρ`. -/
def tests (n v ρ : ℕ) (σ' : ℤˣ) : PMF (List (ZMod P)) :=
  products ((forms n (v % 2 ^ (n - 1))).map fun F => (F (ρ % 2 ^ (n - 1)) : ZMod P))
    (if ρ / 2 ^ (n - 1) = 1 then σ' else -σ')

/-- The public count: the sum of `g`, the top bit of `v`, the count of non-squares among the tests and
`[σ σ' = -1]` is even. -/
def Says (n v : ℕ) (y : List (ZMod P)) (product : ℤˣ) : Prop :=
  Even ((groups n).length + v / 2 ^ (n - 1) + y.countP (¬ IsSquare ·) + if product = -1 then 1 else 0)

/-- **One step.** The `g` tests hold a zero with the chance `1 - (1 - 1/P)^g`, and the mass of a list with a zero reads
neither mask nor sign. The lists with no zero whose count gives the verdict have the mass `2/P^g` each, and the others have
none. In a front `σ' = σ`. -/
def Tests : Prop := ∀ n, 11 ≤ n → n ≤ 27 → ∀ v < 2 ^ n, ∀ ρ < 2 ^ n, ∀ σ σ' : ℤˣ,
  let g := (groups n).length
  (tests n v ρ σ').toOuterMeasure {y | 0 ∈ y} = 1 - (1 - (P : ℝ≥0∞)⁻¹) ^ g ∧
  (∀ ρ₂ < 2 ^ n, ∀ σ₂ y, 0 ∈ y → tests n v ρ σ' y = tests n v ρ₂ σ₂ y) ∧
  ∀ y, 0 ∉ y → tests n v ρ σ' y =
    if y.length = g ∧ (Says n v y (σ * σ') ↔ Above n v ρ σ) then 2 * (P : ℝ≥0∞)⁻¹ ^ g else 0

/-- What the steps show of a nonce with the sign `σ`, beside its openings `v`: the tests of `w` steps in the front, the product
`σ σ'` and the opening `σ - r` of the link, and the tests of `w'` steps in the search. -/
def shown (n : ℕ) {w w' : ℕ} (v ρ : Fin w ⊕ Fin w' → ℕ) (σ : ℤˣ) :
    PMF ((Fin w → List (ZMod P)) × ℤˣ × ZMod P × (Fin w' → List (ZMod P))) := do
  let y ← each w fun i => tests n (v (.inl i)) (ρ (.inl i)) σ
  let σ' ← unif ℤˣ
  let r ← unif (ZMod P)
  let y' ← each w' fun i => tests n (v (.inr i)) (ρ (.inr i)) σ'
  pure (y, σ * σ', (σ : ℤ) - r, y')

/-- **All steps.** Two choices of masks and sign with the same verdicts show the same distribution, and the product of the
signs is uniform. -/
def Shown : Prop := ∀ n, 11 ≤ n → n ≤ 27 → ∀ (w w' : ℕ) (v ρ ρ₂ : Fin w ⊕ Fin w' → ℕ) (σ σ₂ : ℤˣ),
  (∀ i, v i < 2 ^ n ∧ ρ i < 2 ^ n ∧ ρ₂ i < 2 ^ n) →
  ((∀ i, Above n (v i) (ρ i) σ ↔ Above n (v i) (ρ₂ i) σ₂) → shown n v ρ σ = shown n v ρ₂ σ₂) ∧
  (shown n v ρ σ).map (·.2.1) = unif ℤˣ

end MirroredPick
