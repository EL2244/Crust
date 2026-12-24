import Pingo.Scores.Proof.Ends
import Pingo.Scores.Statement.Shells
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt
import Glaze.Proof.LatentAlgebra
import Pingo.Coin.Proof.Lack
import Glaze.Proof.Ratio
import Glaze.Proof.Moment
import Pingo.Relation.Main
import Glaze.Proof.Cheaters
import Glaze.Finer.Pingo.Scores.Proof.CheatersSpec
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Finer.JointTest.Statement.Nonce
import Glaze.Finer.JointTest.Proof.NonceMix
import Glaze.Finer.Pingo.Scores.Proof.Product
import Glaze.Finer.JointTest.Proof.NonceLaw
-- A copy of `Pingo.Scores.Proof.Cheaters` for cells of 11 bits and more signers, cut to what is used here.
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
