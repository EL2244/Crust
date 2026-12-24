import Ml87.Glaze.JointTest.Proof.NonceMatrix
-- A copy of `JointTest.Nonce.Main`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The nonce of a padded latent, on the integers: the theorems -/
namespace JointTest

theorem mixes : Mixes := Proof.mixes
theorem paddedNonce : PaddedNonce := Proof.paddedNonce
theorem imageFlat : ImageFlat := Proof.imageFlat
theorem cosetMass : CosetMass := Proof.cosetMass
theorem smoothing : Smoothing := Proof.smoothing
theorem goodMatrices : GoodMatrices := Proof.goodMatrices
theorem cellsUniform : CellsUniform := Proof.cellsUniform
theorem cosetPairs : CosetPairs := Proof.cosetPairs
theorem checks : Checks := Proof.checks

end JointTest
