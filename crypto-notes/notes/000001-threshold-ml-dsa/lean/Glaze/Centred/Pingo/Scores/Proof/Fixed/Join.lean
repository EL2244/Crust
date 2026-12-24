import Glaze.Centred.Pingo.Scores.Proof.TwistSpec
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
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Statement.KeyCheck
import Glaze.Finer.JointTest.Statement.Nonce
import Glaze.Centred.JointTest.Statement.Steer
import Pingo.Scores.Statement.Shells
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Glaze.Finer.JointTest.Statement.Held
import Glaze.Centred.JointTest.Statement.Core
import Glaze.Centred.JointTest.Statement.Redraw
import Rime.Model.Functions
import Glaze.Finer.Pingo.Scores.Proof.CheatersSpec
import Glaze.Finer.Pingo.Scores.Proof.Cheaters
import Glaze.Finer.JointTest.Proof.Looks
import Glaze.Finer.JointTest.Proof.NonceMatrix
import Glaze.Centred.JointTest.Proof.SteerFit
import Common.Tools.RingConj
import Pingo.Coin.Proof.Window
import Glaze.Centred.JointTest.Proof.Steering
import Common.Smoothing.Proof.Image
import Glaze.Finer.Pingo.Squares.Proof.Rotation
import Glaze.Finer.Pingo.Squares.Proof.Sizes
import Glaze.Finer.Pingo.Squares.Proof.Tail
import Glaze.Proof.Spectrum
import Pingo.Squares.Proof.Counts
import Glaze.Finer.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Pingo.Squares.Proof.Forms
import Glaze.Centred.Pingo.Squares.Proof.Roots
import Common.Tools.Renyi
-- A copy of `Pingo.Scores.Proof.Fixed.Join` for lists of rows, files and three widths, cut to what is used here.
/-! # The share of good images -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Finset Classical Real JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Pingo.Scores.Proof
open Common
open scoped ENNReal Matrix

section Mixtures
variable {X β : Type} [MeasurableSpace X] {a : ℝ}

end Mixtures

/-! ## A lower bound on the share -/

theorem share_ge (A : Mat) : 1 - 2 ^ (-12.4 : ℝ) ≤ (images A).share * #(images A).good := by
  have c : #(images A).good = (q - 1) ^ 1536 :=
    (card_avoid _ _ _ (mem_good A)).trans (congrArg₂ Nat.pow (by rw [Nat.card_zmod]) (by norm_num))
  have a : (1536 / 8380417 : ℝ) ≤ 2 ^ (-12.4 : ℝ) := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-12.4 : ℝ)), ← rpow_mul zero_le_two, show (-12.4 * (5 : ℕ) : ℝ) = -(62 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  have b := one_add_mul_le_pow (a := -(1 / 8380417 : ℝ)) (by norm_num) 1536
  rw [c, show (images A).share = (q : ℝ)⁻¹ ^ 1536 from rfl, Nat.cast_pow, ← mul_pow,
    show (q : ℝ)⁻¹ * (q - 1 : ℕ) = 1 + -(1 / 8380417) by norm_num [q]]
  refine le_trans ?_ b
  push_cast; linarith

end Pingo.Scores.Fixed
