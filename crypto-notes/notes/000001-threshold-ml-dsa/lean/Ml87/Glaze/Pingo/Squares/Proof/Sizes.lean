import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Glaze.Statement.KeyCheck
import Ml87.Glaze.Pingo.Squares.Proof.Walk
import Pingo.Squares.Proof.Short
import Pingo.Squares.Proof.Long0
import Pingo.Squares.Proof.Long1
import Pingo.Squares.Proof.Long2
import Pingo.Squares.Proof.Long3
import Pingo.Squares.Proof.Long4
import Pingo.Squares.Proof.Long5
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.JointTest.Statement.Mix
import Ml87.Glaze.JointTest.Proof.NonceMix
import Glaze.Proof.LatentAlgebra
-- A copy of `Pingo.Squares.Proof.Sizes`, cut to what is used here, with no constant changed.
/-! # The inner product as a sum, and a square under a sum of squares -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation
open scoped RealInnerProductSpace

theorem inner_eq {n : ℕ} (u v : Glaze.Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

variable {M : Fin 257 → Fin 257 → ℤ} {O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257} {ε : ℝ}

theorem sq_le_sum {k : ℕ} (x : Fin k → ℤ) (j : Fin k) : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
  single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

end Pingo.Squares
