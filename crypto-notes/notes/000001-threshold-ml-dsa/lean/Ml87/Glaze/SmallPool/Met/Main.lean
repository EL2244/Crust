import Ml87.Glaze.SmallPool.Witness.Met
/-! # Glaze on a pool of squares: the premises can be met -/
namespace Ml87.Glaze.SmallPool

theorem keyTestsMet : _root_.Glaze.Game.Joined.KeyTestsMet := _root_.Glaze.Game.Joined.Check.keyTestsMet
theorem keyMet : _root_.Glaze.Game.Joined.KeyMet := _root_.Glaze.Game.Joined.Check.keyMet
theorem signsKeyed : _root_.Glaze.Game.Joined.OnEngine.Squares.SignsKeyed := _root_.Glaze.Game.Joined.OnEngine.Squares.signsKeyed
theorem together : _root_.Glaze.Game.Joined.OnEngine.Squares.Together := _root_.Glaze.Game.Joined.OnEngine.Squares.together

end Ml87.Glaze.SmallPool
