import LowerBounds.Nonce.Tiles.Proof
/-! # Exact tests on a tile: the theorems -/
namespace LowerBounds.Nonce.Tiles.Main
theorem sharedMass : SharedMass := Tiles.sharedMass
theorem productTiles : ProductTiles := Tiles.productTiles
theorem uniformBox : UniformBox := Tiles.uniformBox
theorem anyTile : AnyTile := Tiles.anyTile
end LowerBounds.Nonce.Tiles.Main
