import JointTest.Proof.NonceMatrix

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
