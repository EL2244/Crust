import Common.Hops.Proof.Tally
/-! # The counts of a layer count the calls of its run -/
namespace Common.Hop
theorem layerCounts : Tally.Layers := Tally.layers
theorem smallLayers : Tally.SmallLayers := Tally.smallLayers
end Common.Hop
