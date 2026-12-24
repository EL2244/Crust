import Rime.Mldsa87.Proof.BoxPlan
import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Witness.Live.Spec
/-! # The stamped form: witnesses for the sampler of the box

Openers and Room meet the premises on the sampler, and Needed is a control. Calm is a test on a row, which no claim here reads. No claim here plays a release or
a win in the games between the box and the ideal box.
The sampler of the witness is a table with no bound on its cost. -/
noncomputable section
namespace Rime.Mldsa87.Box.Wit
open Classical Finset Function Shared.Games Common
/-- For each gadget and each chance of failure below 1, some sampler serves all cells and lies within δ of its laws. So
small distances alone do not show that a sampler is feasible. -/
def Openers : Prop := ∀ (ρ : Row) (gad : Mat → Cols ρ) (φ δ : ℝ), ρ.Fine → 0 ≤ φ → φ < 1 → 0 < δ →
  ∃ (n : ℕ) (O : Opener ρ (Fin (n + 1))), O.gad = gad ∧ O.φ = φ ∧ (∀ d, O.serves d) ∧ O.lost = 0 ∧ O.far ≤ δ ∧ O.farSum ≤ δ
def Room : Prop := ∀ ρ : Row, ρ.Sizes → ∃ φ : ℝ, 0 < φ ∧ ∀ (Cn : Type) (O : Opener ρ Cn), O.φ = φ → O.Ok
/-- A control: a sampler with φ = 0 that always fails is at distance 1 from its laws. -/
def Needed : Prop := ∀ (ρ : Row) (O : Opener ρ Unit), ρ.Fine → O.φ = 0 → (∀ d, O.serves d) → (∀ A d c, (O.one A d c).2 = none) →
  (∀ A h c e o d r, (O.sum A h c e o d r).2 = none) → (∃ c, admissible ρ.filt c) → O.far = 1 ∧ O.farSum = 1
structure Calm (ρ : Row) : Prop where
  (fine : ρ.Fine) (piece : ∃ X, ρ.dist.draw X = some 0) (slot : ∀ j, ∃ X, ρ.draw j X = some 0)
  (check : keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt 0) (accept : ∀ c, Constants.acceptCut ρ.Z ρ.L ρ.lnMZ c 0 0 0)
  (digits : ∃ u : Mixes ρ, narrow u) (ball : ∃ o, admissible ρ.filt (sampleInBall o))
end Rime.Mldsa87.Box.Wit
