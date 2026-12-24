import Glaze.BlockKeys.Proof.Pieces
/-! # Sharings on two blocks: the theorems -/
namespace Glaze.BlockKeys

theorem bound : Bound := Proof.bound
theorem besidePublic : Public := Proof.public'
theorem attained : Attained := Proof.attained
theorem approached : Approached := Proof.approached
theorem threeOfFive : ThreeOfFive := Proof.threeOfFive

end Glaze.BlockKeys
