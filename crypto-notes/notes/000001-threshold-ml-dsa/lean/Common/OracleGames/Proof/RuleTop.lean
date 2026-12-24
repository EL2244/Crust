import Common.OracleGames.Proof.RuleOf
import Common.OracleGames.Proof.HideTop
import Common.OracleGames.Proof.SearchTop
import Common.OracleGames.Proof.CollideTop
import Common.OracleGames.Proof.SmallRangeTop
/-! # The rules hold for programs with q calls -/
namespace Common
theorem counted : Counted := counted_of Hide.counted Search.counted Collide.counted SmallRange.counted
end Common
