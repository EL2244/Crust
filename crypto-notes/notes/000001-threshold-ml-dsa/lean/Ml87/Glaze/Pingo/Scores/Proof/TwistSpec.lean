import Ml87.Glaze.Pingo.Scores.Proof.CheatersSpec
import Common.Threshold
import Ml87.Glaze.Common.Hardness
import Common.Oracle
import Ml87.Common.Dist
import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Pingo.Folding.Prime
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Pingo.Coin.Statement.Rows
import Glaze.Statement.KeyCheck
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.JointTest.Statement.Steer
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.Attempt
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.JointTest.Statement.Core
import Ml87.Glaze.Pingo.Squares.Proof.ProgramsSpec
import Ml87.Glaze.Steps.Statement.Chain
import Ml87.Glaze.Game.Statement.Rotation
-- A copy of `Pingo.Scores.Statement.Twist`, cut to what is used here, with no constant changed.
/-! # The words that the program for the rotation keeps

These are steps of the proof of `Game.SpecNearHaar`, and no claim of Glaze reads them, while those of `Ml87/Pingo` do. The model is that of `Game/Statement/Rotation`. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze.Game.Spec
open Common
open scoped ENNReal

/-- The pairs of words of all vectors. -/
abbrev Stream := Fin 257 → Fin 129 → Words

/-- The two rules that keep the words of vector `t`: no first word is small, and the vector is long. -/
def Kept (t : Fin 257) (w : Fin 129 → Words) : Prop :=
  (∀ j, 2 ^ 28 ≤ (w j).1.val) ∧ (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2

/-- The words that the loops keep. -/
abbrev KeptWords := {ω : Stream // ∀ t, Kept t (ω t)}

/-- The kept vectors at 28 bits. -/
def vectors (ω : Stream) : Squares.Vectors := ⟨fun t => vector t (ω t)⟩

/-- One rotation of independent kept words is void with chance at most `2⁻¹⁸⁰`, where proofs/glaze.md computes `2⁻¹⁸⁴`. Glaze runs no test for this event, and pays
for it within the `2^-169.9` of its lemma R. -/
def VoidIsRare : Prop := (indep kept).toOuterMeasure {ω | (vectors ω).Void} ≤ 2⁻¹ ^ 180

end Pingo.Scores
