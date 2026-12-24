import Ml87.Glaze.Pingo.Scores.Proof.CheatersSpec
import Ml87.Glaze.Pingo.Scores.Proof.Ends
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.JointTest.Statement.Mix
import Ml87.Glaze.JointTest.Statement.Nonce
import Ml87.Common.Dist
import Common.Oracle
import Glaze.Statement.Attempt
import Ml87.Glaze.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
import Ml87.Glaze.Pingo.Scores.Proof.Product
import Ml87.Glaze.JointTest.Proof.NonceLaw
import Ml87.Glaze.Common.Tools.Mean
import Pingo.Coin.Proof.Log
import Glaze.Proof.Ratio
import Ml87.Glaze.Steps.Proof.Moment
import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Glaze.Pingo.Relation.Proof.Batch
import Glaze.Proof.Cheaters
-- A copy of `Pingo.Scores.Proof.Cheaters`, cut to what is used here, with no constant changed.
/-! # The cosine of two unit vectors under a uniform rotation -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical Glaze JointTest JointTest.Proof Pingo.Coin
open Pingo.Relation
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace
variable {J T : Type} [Fintype J] [MeasurableSpace T] {τ : Measure T} {rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257}

theorem preserving_cosine {n : ℕ} [IsProbabilityMeasure τ] {rot : T → Vec (n + 1) ≃ₗᵢ[ℝ] Vec (n + 1)}
    (hH : ∀ a, ‖a‖ = 1 → τ.map (rot · a) = sphereLaw (n + 1))
    (hm : Measurable fun p : T × Vec (n + 1) => rot p.1 p.2) {k a : Vec (n + 1)} (hk : ‖k‖ = 1) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun t => -⟪k, rot t a⟫) τ (projLaw n 1) := by
  have m1 : Measurable fun t => rot t a := by exact hm.comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun v : Vec (n + 1) => -⟪k, v⟫ := by fun_prop
  have a1 : MeasurePreserving (fun t => rot t a) τ (sphereLaw (n + 1)) := ⟨m1, hH a ha⟩
  have a2 : MeasurePreserving (fun v : Vec (n + 1) => -⟪k, v⟫) (sphereLaw (n + 1)) (projLaw n 1) :=
    ⟨m2, sphereLaw_map_inner n k 1 hk zero_le_one⟩
  exact a2.comp a1

end Pingo.Scores.Proof
