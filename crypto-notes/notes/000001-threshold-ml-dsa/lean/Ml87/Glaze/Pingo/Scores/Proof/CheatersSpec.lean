import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Ml87.Glaze.JointTest.Statement.Mix
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Common.Dist
import Common.Oracle
import Glaze.Statement.Attempt
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Glaze.Statement.Forced
-- A copy of `Pingo.Scores.Statement.Cheaters`, cut to what is used here, with no constant changed.
/-! # A rotation that sends each unit vector to a uniform one

This is a tool for the proof of `Game.SpecNearHaar`, and no claim of Glaze reads it, while those of `Ml87/Pingo` do. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze
open Common hiding Vec
open scoped ENNReal

variable (T : Type) [MeasurableSpace T] (τ : Measure T) (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257)

/-- On a probability space, the rotation sends each fixed unit vector to a uniform unit vector. A Haar rotation does so (Glaze's
`ForcedDirection`). It can hold only for a rotation of hidden reals, and fails for each program on words. -/
def Exact : Prop := IsProbabilityMeasure τ ∧ (∀ a, ‖a‖ = 1 → τ.map (rot · a) = sphereLaw 257) ∧
  Measurable fun p : T × Vec 257 => rot p.1 p.2

end Pingo.Scores
