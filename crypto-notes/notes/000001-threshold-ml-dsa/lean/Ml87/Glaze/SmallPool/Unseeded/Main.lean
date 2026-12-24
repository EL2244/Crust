import Ml87.Glaze.SmallPool.Proof.Unseeded
/-! # Glaze on a pool of squares with a dealer that draws directly: the theorems -/
namespace Ml87.Glaze.SmallPool

theorem Unseeded.onEngine : _root_.Glaze.Game.Joined.OnEngine.Squares.Unseeded.Closed := _root_.Glaze.Game.Joined.OnEngine.Squares.Unseeded.closed
theorem Unseeded.withCode : _root_.Glaze.Game.Joined.OnEngine.Squares.Unseeded.WithCode := _root_.Glaze.Game.Joined.OnEngine.Squares.Unseeded.withCode

end Ml87.Glaze.SmallPool
