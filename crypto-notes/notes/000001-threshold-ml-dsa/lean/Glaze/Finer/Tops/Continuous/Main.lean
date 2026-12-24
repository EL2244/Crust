import Glaze.Finer.Game.Continuous.Main
import Glaze.Finer.Game.UniformReals.Main
import Glaze.Finer.Game.Decision.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits: the ends at MLWE with continuous errors -/
namespace Glaze.Finer
open _root_.Glaze

theorem toContinuous : _root_.Glaze.Game.ToContinuous := _root_.Glaze.Game.AtReals.toContinuous
theorem gridLink : _root_.Glaze.Game.GridLink := _root_.Glaze.Game.AtReals.gridLink
theorem linkCost : _root_.Glaze.Game.LinkCost := _root_.Glaze.Game.AtReals.linkCost
theorem fractionsBlind : _root_.Glaze.Game.FractionsBlind := _root_.Glaze.Game.AtReals.fractionsBlind
theorem wellDefined : _root_.Glaze.Game.Defined := _root_.Glaze.Game.AtReals.wellDefined
theorem poolToContinuous : _root_.Glaze.Game.PoolToContinuous := _root_.Glaze.Game.AtReals.poolToContinuous
theorem wholeToContinuous : _root_.Glaze.Game.WholeToContinuous := _root_.Glaze.Game.AtReals.wholeToContinuous
theorem Whole.printedContinuous : _root_.Glaze.Game.PrintedContinuous := _root_.Glaze.Game.AtReals.printedContinuous
theorem Whole.endsLinked : _root_.Glaze.Game.EndsLinked := _root_.Glaze.Game.AtReals.endsLinked
theorem All.continuous : _root_.Glaze.Game.All.Continuous := _root_.Glaze.Game.AtReals.allContinuous
theorem Closed.continuousEnd : _root_.Glaze.Game.ClosedContinuous := _root_.Glaze.Game.AtReals.continuousEnd
theorem Generated.shiftedContinuous : _root_.Glaze.Game.Generated.ShiftedContinuous := _root_.Glaze.Game.AtReals.shiftedContinuous
theorem Generated.shiftedLinked : _root_.Glaze.Game.Generated.ShiftedLinked := _root_.Glaze.Game.AtReals.shiftedLinked
theorem Generated.unforgedContinuous : _root_.Glaze.Game.Generated.UnforgedContinuous := _root_.Glaze.Game.AtReals.unforgedContinuous
theorem Generated.unforgedWiredContinuous : _root_.Glaze.Game.Generated.UnforgedWiredContinuous := _root_.Glaze.Game.AtReals.unforgedWiredContinuous
theorem Generated.onRealMessagesContinuous : _root_.Glaze.Game.Generated.Engined.OnRealMessagesContinuous := _root_.Glaze.Game.AtReals.onRealMessagesContinuous
theorem Generated.closedKeysContinuous : _root_.Glaze.Game.Generated.ClosedKeysContinuous := _root_.Glaze.Game.AtReals.closedKeysContinuous
theorem Generated.closedWiredContinuous : _root_.Glaze.Game.Generated.ClosedWiredContinuous := _root_.Glaze.Game.AtReals.closedWiredContinuous
theorem Generated.closedEngineContinuous : _root_.Glaze.Game.Generated.Engined.ClosedEngineContinuous := _root_.Glaze.Game.AtReals.closedEngineContinuous
theorem UniformReals.near : _root_.Glaze.Game.UniformReals.Near := _root_.Glaze.Game.UniformReals.Main.near
theorem UniformReals.floor : _root_.Glaze.Game.UniformReals.Floor := _root_.Glaze.Game.UniformReals.Main.floor
theorem UniformReals.solved : _root_.Glaze.Game.UniformReals.Solved := _root_.Glaze.Game.UniformReals.Main.solved
theorem Decision.link : _root_.Glaze.Game.Decision.Link := _root_.Glaze.Game.Decision.Main.link
theorem Decision.back : _root_.Glaze.Game.Decision.Back := _root_.Glaze.Game.Decision.Main.back
theorem Decision.backRatio : _root_.Glaze.Game.Decision.BackRatio := _root_.Glaze.Game.Decision.Main.backRatio
theorem Decision.blind : _root_.Glaze.Game.Decision.Blind := _root_.Glaze.Game.Decision.Main.blind
theorem Decision.won : _root_.Glaze.Game.Decision.Won := _root_.Glaze.Game.Decision.Main.won

end Glaze.Finer
