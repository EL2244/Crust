import LowerBounds.Nonce.Offset.Proof.Numbers
/-! # A public offset and a narrow Gaussian term: the theorems -/
namespace LowerBounds.Nonce.Offset.Main
theorem offsetBound : OffsetBound := Offset.offsetBound
theorem secondBlock : SecondBlock := Offset.secondBlock
end LowerBounds.Nonce.Offset.Main
