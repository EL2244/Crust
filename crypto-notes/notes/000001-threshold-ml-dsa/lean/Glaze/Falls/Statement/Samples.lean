import Mathlib

/-!
# Samples do not wait for a fall

This is Proposition 5 of proofs/glaze-lasting-samples-adaptive.md, a bound on simulators for the lasting key under falls, with a set of bad states added. A
simulator has sent samples for a standing prover, and the adversary has
read their vectors. At the fall the simulator draws the directions of the opened leaves, and it shows an own secret. Each own
secret rounds the samples to one list of values, so few lists pass.

What the model takes and leaves.
* The state before the fall fixes samples and vectors. It has any distribution, and the simulator picks the own secret with
  the directions or after them.
* The shown values fix the directions. The places are those that hold directions. If more than directions is drawn at the fall,
  read `Directions` as the lists of values at all places.
* A sample *rounds* to `w` if its distance from `ce w` plus the product lies in `[-ce/2, ce/2)`.
* The bound on masses may fail on a set of bad states, whose mass is added.
* The claim binds simulators of this class, and no attacker.
* That a coefficient of the own secret takes 311 values and that a direction has 2,360 bits are inputs, computed outside Lean.
  The second holds up to a cosine of 0.8 in size, so states with a cosine of larger size are bad.
-/

noncomputable section

namespace Glaze.Falls.Samples

open Finset
open scoped ENNReal

/-- The sample `cm` rounds to `w` modulo `p` under the vector `va` and the own secret `os`, at the modulus `p ce`. -/
def Rounds {Entry : Type} [Fintype Entry] (p ce : ℕ) (cm : ℤ) (va os : Entry → ℤ) (w : ZMod p) : Prop :=
  ∃ x : ℤ, -(ce : ℤ) ≤ 2 * x ∧ 2 * x < ce ∧ cm - ∑ e, va e * os e ≡ ce * w.val + x [ZMOD p * ce]

/-- **The bound.** Places have their own `p` and `ce`. Let each list of directions have mass at most `μ` given a state that is not
bad. Then the shown secret lies in the set of the sampler and rounds all samples to the shown values with chance at most `μ`
times the size of this set, plus the mass of the bad states. Proposition 5 of proofs/glaze-lasting-samples-adaptive.md takes `μ = 2^(-n H_∞)` and the size `2^ℓ_os`, with no bad state. -/
def Claim : Prop :=
  ∀ (State Place Entry Directions : Type) [Fintype Entry] (p ce : Place → ℕ) (cm : State → Place → ℤ)
    (va : State → Place → Entry → ℤ) (shown : State → Directions → (i : Place) → ZMod (p i)) (sampler : Finset (Entry → ℤ))
    (before : PMF State) (fall : State → PMF (Directions × (Entry → ℤ))) (μ : ℝ≥0∞) (bad : Set State),
    (∀ i, 0 < p i) → (∀ σ, Function.Injective (shown σ)) → (∀ σ ∉ bad, ∀ d, (fall σ).map Prod.fst d ≤ μ) →
    (before.bind fun σ => (fall σ).map fun x => (σ, x)).toOuterMeasure
      {z | z.2.2 ∈ sampler ∧ ∀ i, Rounds (p i) (ce i) (cm z.1 i) (va z.1 i) z.2.2 (shown z.1 z.2.1 i)} ≤
      sampler.card * μ + before.toOuterMeasure bad

/-- **The figures.** With 311 values for each of 256 coefficients, rank 39 gives under `2^82700` secrets. At 2,360 bits for a
direction the first term of the bound is at most `2^-128` for 36 proofs at rank 39 and for 38 at rank 42. Nothing here says that
fewer proofs can be simulated. -/
def Figures : Prop :=
  311 ^ (39 * 256) < 2 ^ 82700 ∧ ∀ (size : ℕ) (μ : ℝ≥0∞),
    (size ≤ 311 ^ (39 * 256) → μ ≤ (2 ^ (36 * 2360))⁻¹ → size * μ ≤ (2 ^ 128)⁻¹) ∧
    (size ≤ 311 ^ (42 * 256) → μ ≤ (2 ^ (38 * 2360))⁻¹ → size * μ ≤ (2 ^ 128)⁻¹)

end Glaze.Falls.Samples

end
