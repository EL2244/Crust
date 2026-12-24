import Common.Threshold
import Common.Hardness
import Pingo.Relation.Statement
import Pingo.Masks.Statement.Piece
import Pingo.Seeds.Statement.Responses
import Pingo.Seeds.Statement.Toss
import Pingo.Folding.Statement.FiatShamir
import Pingo.Coin.Statement
import Pingo.Folding.Prime
import Pingo.Squares.Statement.Scan
import Pingo.Relation.Statement.Sound
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Glaze.Statement.KeyCheck
import Pingo.Scores.Statement.Shells
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Pingo.Bound.Statement.Terms
import Glaze.Finer.Pingo.Scores.Proof.CheatersSpec
import Glaze.Finer.JointTest.Statement.Nonce
import Glaze.Finer.JointTest.Statement.Steer
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Finer.JointTest.Statement.Held
import Glaze.Finer.JointTest.Statement.Core
import Glaze.Finer.Pingo.Squares.Proof.ProgramsSpec
import Glaze.Finer.Game.Statement.Rotation
-- A copy of a part of `Pingo.Scores.Statement.Twist` for cells of 11 bits and more signers.
/-! # The words that the program for the rotation keeps

These are steps of the proof of `Game.SpecNearHaar`, and no claim reads them. The model is that of `Game/Statement/Rotation`. -/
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
