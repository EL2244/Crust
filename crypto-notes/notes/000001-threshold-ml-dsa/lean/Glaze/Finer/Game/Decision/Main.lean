import Glaze.Finer.Game.Proof.Decision
-- A copy of `Glaze.Game.Decision.Main` for cells of 11 bits and more signers.
/-! # Glaze: grid MLWE and continuous errors as decision problems -/
namespace Glaze.Game.Decision.Main

theorem link : Link := Decision.link
theorem back : Back := Decision.back
theorem backRatio : BackRatio := Decision.backRatio
theorem blind : Blind := Decision.blind
theorem won : Won := Decision.won

end Glaze.Game.Decision.Main
