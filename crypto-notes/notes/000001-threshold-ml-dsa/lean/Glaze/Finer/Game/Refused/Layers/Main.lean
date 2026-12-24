import Glaze.Finer.Game.Refused.Layers.Proof
/-! # Glaze at ML-DSA-65 with cells of 11 bits, when commands to reshare count for nothing: the pool and the argument -/
namespace Glaze.Finer.Refused.Layers
theorem meets : _root_.Glaze.Game.Refused.Layers.Meets := _root_.Glaze.Game.Refused.Layers.Proof.meets
theorem poolToKeyOnly : _root_.Glaze.Game.Refused.Layers.PoolToKeyOnly := _root_.Glaze.Game.Refused.Layers.Proof.pool
theorem wholeToKeyOnly : _root_.Glaze.Game.Refused.Layers.WholeToKeyOnly := _root_.Glaze.Game.Refused.Layers.Proof.whole
end Glaze.Finer.Refused.Layers
