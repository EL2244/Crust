import Ml87.Glaze.Game.Continuous.Main
import Ml87.Glaze.Game.UniformReals.Main
import Ml87.Glaze.Game.Decision.Main
/-! # Glaze at ML-DSA-87: the ends at MLWE with continuous errors -/
namespace Ml87.Glaze
open _root_.Glaze

theorem toContinuous : Game.ToContinuous := Game.AtReals.toContinuous
theorem gridLink : Game.GridLink := Game.AtReals.gridLink
theorem linkCost : Game.LinkCost := Game.AtReals.linkCost
theorem fractionsBlind : Game.FractionsBlind := Game.AtReals.fractionsBlind
theorem wellDefined : Game.Defined := Game.AtReals.wellDefined
theorem poolToContinuous : Game.PoolToContinuous := Game.AtReals.poolToContinuous
theorem wholeToContinuous : Game.WholeToContinuous := Game.AtReals.wholeToContinuous
theorem Whole.printedContinuous : Game.PrintedContinuous := Game.AtReals.printedContinuous
theorem Whole.endsLinked : Game.EndsLinked := Game.AtReals.endsLinked
theorem All.continuous : Game.All.Continuous := Game.AtReals.allContinuous
theorem Closed.continuousEnd : Game.ClosedContinuous := Game.AtReals.continuousEnd
theorem Generated.shiftedContinuous : Game.Generated.ShiftedContinuous := Game.AtReals.shiftedContinuous
theorem Generated.shiftedLinked : Game.Generated.ShiftedLinked := Game.AtReals.shiftedLinked
theorem Generated.unforgedContinuous : Game.Generated.UnforgedContinuous := Game.AtReals.unforgedContinuous
theorem Generated.unforgedWiredContinuous : Game.Generated.UnforgedWiredContinuous := Game.AtReals.unforgedWiredContinuous
theorem Generated.onRealMessagesContinuous : Game.Generated.Engined.OnRealMessagesContinuous := Game.AtReals.onRealMessagesContinuous
theorem Generated.closedKeysContinuous : Game.Generated.ClosedKeysContinuous := Game.AtReals.closedKeysContinuous
theorem Generated.closedWiredContinuous : Game.Generated.ClosedWiredContinuous := Game.AtReals.closedWiredContinuous
theorem Generated.closedEngineContinuous : Game.Generated.Engined.ClosedEngineContinuous := Game.AtReals.closedEngineContinuous
theorem UniformReals.near : Game.UniformReals.Near := Game.UniformReals.Main.near
theorem UniformReals.floor : Game.UniformReals.Floor := Game.UniformReals.Main.floor
theorem UniformReals.solved : Game.UniformReals.Solved := Game.UniformReals.Main.solved
theorem Decision.link : Game.Decision.Link := Game.Decision.Main.link
theorem Decision.back : Game.Decision.Back := Game.Decision.Main.back
theorem Decision.backRatio : Game.Decision.BackRatio := Game.Decision.Main.backRatio
theorem Decision.blind : Game.Decision.Blind := Game.Decision.Main.blind
theorem Decision.won : Game.Decision.Won := Game.Decision.Main.won

end Ml87.Glaze
