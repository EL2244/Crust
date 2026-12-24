import Ml87.Glaze.Game.Proof.Decision
-- A copy of `Glaze.Game.Decision.Main` at the constants of ML-DSA-87.
/-! # Glaze: grid MLWE and continuous errors as decision problems -/
namespace Glaze.Game.Decision.Main

theorem link : Link := Decision.link
theorem back : Back := Decision.back
theorem backRatio : BackRatio := Decision.backRatio
theorem blind : Blind := Decision.blind
theorem won : Won := Decision.won

end Glaze.Game.Decision.Main
