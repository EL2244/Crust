import Glaze.Game.Refused.Proof
/-! # Glaze when a refused command to reshare counts for nothing: the theorems -/
namespace Glaze.Game.Refused.Main
theorem meets : Meets := Proof.meets
theorem toKeyOnly : ToKeyOnly := Proof.toKeyOnly
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem overCoins : Closed := Proof.closed
end Glaze.Game.Refused.Main
