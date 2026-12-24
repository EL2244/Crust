import Ml87.Glaze.Centred.Pingo.Scores.Proof.TwistSpec
import Common.Threshold
import Ml87.Glaze.Common.Hardness
import Common.Oracle
import Ml87.Common.Dist
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Pingo.Folding.Prime
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Glaze.Statement.KeyCheck
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Glaze.Centred.JointTest.Statement.Steer
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.Attempt
import Ml87.Glaze.JointTest.Statement.Held
import Ml87.Glaze.Centred.JointTest.Statement.Core
import Ml87.Glaze.Centred.JointTest.Statement.Redraw
import Ml87.Glaze.Rime.Model.Functions
import Ml87.Glaze.Pingo.Scores.Proof.CheatersSpec
import Ml87.Glaze.Pingo.Scores.Proof.Cheaters
import Ml87.Glaze.JointTest.Proof.Looks
import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
import Ml87.Glaze.Common.Tools.RingConj
import Pingo.Coin.Proof.Log
import Ml87.Glaze.Centred.JointTest.Proof.Steering
import Ml87.Glaze.Common.Smoothing.Proof.Image
import Ml87.Glaze.Pingo.Squares.Proof.Rotation
import Ml87.Glaze.Pingo.Squares.Proof.Sizes
import Ml87.Glaze.Pingo.Squares.Proof.Tail
import Ml87.Glaze.Steps.Proof.Spectrum
import Ml87.Glaze.Pingo.Squares.Proof.Walk
import Pingo.Squares.Proof.Short
import Pingo.Squares.Proof.Long0
import Pingo.Squares.Proof.Long1
import Pingo.Squares.Proof.Long2
import Pingo.Squares.Proof.Long3
import Pingo.Squares.Proof.Long4
import Pingo.Squares.Proof.Long5
import Ml87.Glaze.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Ml87.Glaze.Centred.Pingo.Squares.Proof.Roots
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Glaze.Centred.Pingo.Scores.Proof.Fixed.Join` at the constants of ML-DSA-87.
/-! # The share of good images -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Finset Classical Real JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Pingo.Scores.Proof
open Common
open scoped ENNReal Matrix

/-! ## A lower bound on the share -/

theorem share_ge (A : Mat) : 1 - 2 ^ (-11.9 : ℝ) ≤ (images A).share * #(images A).good := by
  have c : #(images A).good = (q - 1) ^ 2048 :=
    (card_avoid _ _ _ (mem_good A)).trans (congrArg₂ Nat.pow (by rw [Nat.card_zmod]) (by norm_num))
  have a : (2048 / 8380417 : ℝ) ≤ 2 ^ (-11.9 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-11.9 : ℝ)), ← rpow_mul zero_le_two, show (-11.9 * (10 : ℕ) : ℝ) = -(119 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  have b := one_add_mul_le_pow (a := -(1 / 8380417 : ℝ)) (by norm_num) 2048
  rw [c, show (images A).share = (q : ℝ)⁻¹ ^ 2048 from rfl, Nat.cast_pow, ← mul_pow,
    show (q : ℝ)⁻¹ * (q - 1 : ℕ) = 1 + -(1 / 8380417) by norm_num [q]]
  refine le_trans ?_ b
  push_cast; linarith

end Pingo.Scores.Fixed
