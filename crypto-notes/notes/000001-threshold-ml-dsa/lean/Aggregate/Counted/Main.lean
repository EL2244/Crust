import Aggregate.Counted.Proof.Top
import Aggregate.Counted.Proof.Fits
import Aggregate.Counted.Proof.Planted.Top
import Aggregate.Counted.Proof.Planted.FlatDigest
import Aggregate.Counted.Proof.Planted.TwoLayer
import Aggregate.Counted.Proof.Planted.MoreLayers
import Aggregate.Counted.Proof.Planted.Whole
import Aggregate.Counted.Proof.Planted.WholeTree
/-! The theorems on counted reductions for aggregates. The claims stand in `Aggregate.Counted.Statement` and the files below it. -/
namespace Aggregate.Forgers
theorem shortPrograms : Counted :=
  counted
theorem flat : FlatBound :=
  flat_of counted
theorem flatSteps : Steps :=
  steps_le
theorem flatPriced : Priced :=
  priced_of flat
end Aggregate.Forgers
namespace Aggregate.Planted
theorem shortForger : Forger :=
  forges
theorem shortTester : Tester :=
  tests
theorem shortPlayer : Plays :=
  plays
theorem flatDigestBound : DigestBound :=
  digest_of forges tests
theorem flatWholeBound : WholeBound :=
  whole_of forges tests
theorem digestSteps : DigestSteps :=
  digestSteps_le
theorem digestPriced : DigestPriced :=
  digestPriced_of flatDigestBound flatWholeBound
theorem twoLayers : TwoLayerBound :=
  Layers.twoLayer_of forges tests plays
theorem tree : TreeBound :=
  Layers.tree_of forges tests plays
theorem twoLayersPriced : TwoLayerPriced :=
  Layers.twoLayer_priced twoLayers
theorem treePriced : TreePriced :=
  Layers.tree_priced tree
theorem layerSteps : LayerSteps :=
  Layers.steps_le
theorem ringLayers : RingBound :=
  More.ring_of forges tests plays
theorem ringPriced : RingPriced :=
  More.ring_priced ringLayers
theorem highLayers : HighBound :=
  More.high_of forges tests plays
theorem highSteps : HighSteps :=
  More.high_steps
theorem highPriced : HighPriced :=
  More.high_priced highLayers
theorem onePlayer : Programmed :=
  programmed
theorem moverCount : MoverSteps :=
  Joined.mover_steps
theorem wholeCounted : WholeCounted :=
  Joined.whole_of forges tests programmed
end Aggregate.Planted
