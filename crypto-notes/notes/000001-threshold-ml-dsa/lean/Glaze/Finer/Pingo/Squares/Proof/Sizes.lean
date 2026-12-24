import Pingo.Squares.Statement.Scan
import Pingo.Relation.Statement.Sound
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Glaze.Statement.KeyCheck
import Pingo.Squares.Proof.Counts
import Glaze.Proof.LatentAlgebra
import Glaze.Finer.JointTest.Statement.Mix
import Glaze.Finer.JointTest.Proof.NonceMix
-- A copy of `Pingo.Squares.Proof.Sizes` for cells of 11 bits and more signers, cut to what is used here.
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
