import Glaze.Finer.Game.Refused.Proof
/-! # Glaze at ML-DSA-65 with cells of 11 bits, when a refused command to reshare counts for nothing: the theorems -/
namespace Glaze.Finer.Refused
theorem meets : _root_.Glaze.Game.Refused.Meets := _root_.Glaze.Game.Refused.Proof.meets
theorem toKeyOnly : _root_.Glaze.Game.Refused.ToKeyOnly := _root_.Glaze.Game.Refused.Proof.toKeyOnly
theorem unforgeable : _root_.Glaze.Game.Refused.Unforgeable := _root_.Glaze.Game.Refused.Proof.unforgeable
theorem overCoins : _root_.Glaze.Game.Refused.Closed := _root_.Glaze.Game.Refused.Proof.closed
end Glaze.Finer.Refused
