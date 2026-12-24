import Pingo.Scores.Statement.Shells
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Pingo.Relation.Statement.Sound
import Glaze.Statement.Forced
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Finer.JointTest.Statement.Nonce
-- A copy of a part of `Pingo.Scores.Statement.Cheaters` for cells of 11 bits and more signers.
/-! # A rotation that sends each unit vector to a uniform one

This is a tool for the proof of `Game.SpecNearHaar`, and no claim reads it. Pingo's lemmas on scores are not copied. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze JointTest Pingo.Coin Pingo.Relation
open Common hiding Vec
open scoped ENNReal

variable (T : Type) [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)

/-- On a probability space, the rotation sends each fixed unit vector to a uniform unit vector. A Haar rotation does so (Glaze's
`ForcedDirection`). It can hold only for a rotation of hidden reals, and fails for each program on words. -/
def Exact : Prop := IsProbabilityMeasure τ ∧ (∀ a, ‖a‖ = 1 → τ.map (rot · a) = sphereLaw 257) ∧
  Measurable fun p : T × Vec 257 => rot p.1 p.2

end Pingo.Scores
