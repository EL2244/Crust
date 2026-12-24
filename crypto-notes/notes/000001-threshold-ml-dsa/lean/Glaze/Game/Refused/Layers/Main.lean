import Glaze.Game.Refused.Layers.Proof
/-! # Glaze, when commands to reshare count for nothing: the pool, the argument and key secrecy -/
namespace Glaze.Game.Refused.Layers.Main
theorem meets : _root_.Glaze.Game.Refused.Layers.Meets := _root_.Glaze.Game.Refused.Layers.Proof.meets
theorem poolToKeyOnly : _root_.Glaze.Game.Refused.Layers.PoolToKeyOnly := _root_.Glaze.Game.Refused.Layers.Proof.pool
theorem wholeToKeyOnly : _root_.Glaze.Game.Refused.Layers.WholeToKeyOnly := _root_.Glaze.Game.Refused.Layers.Proof.whole
theorem keySecret : _root_.Glaze.Game.Refused.Layers.KeySecret := _root_.Glaze.Game.Refused.Layers.Proof.secret
end Glaze.Game.Refused.Layers.Main
