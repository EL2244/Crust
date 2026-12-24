import Glaze.Finer.Game.Proof.ContinuousEnds
import Glaze.Finer.Game.Proof.Generated.WireContinuous
import Glaze.Finer.Game.Generated.Main
/-! # Glaze at `T < N`: the theorems that end at MLWE with continuous errors -/
namespace Glaze.Game.AtReals

theorem toContinuous : ToContinuous := toContinuous_of toKeyOnly JointTest.ends
theorem gridLink : GridLink := grid_link
theorem linkCost : LinkCost := link_cost
theorem fractionsBlind : FractionsBlind := fractions_blind
theorem wellDefined : Defined := defined
theorem poolToContinuous : PoolToContinuous := poolToContinuous_of realizes toContinuous
theorem wholeToContinuous : WholeToContinuous := wholeToContinuous_of argues poolToContinuous
theorem endsLinked : EndsLinked := endsLinked_of JointTest.ends
theorem printedContinuous : PrintedContinuous := printedContinuous_of Whole.printed endsLinked
theorem allContinuous : All.Continuous := All.continuous_of All.Main.around printedContinuous
theorem continuousEnd : ClosedContinuous := closedContinuous_of printedContinuous
open Generated
theorem shiftedContinuous : ShiftedContinuous :=
  shiftedContinuous_of arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate
theorem shiftedLinked : ShiftedLinked := shiftedLinked_of arguesLate realizesLate callingLate
theorem unforgedContinuous : UnforgedContinuous := unforgedContinuous_of Main.plants Main.picks shiftedContinuous
theorem unforgedWiredContinuous : UnforgedWiredContinuous := unforgedWiredContinuous_of Main.served Main.provides Main.seals unforgedContinuous
theorem onRealMessagesContinuous : Engined.OnRealMessagesContinuous := Engined.onRealMessagesContinuous_of Main.wireToCoins unforgedWiredContinuous
theorem closedKeysContinuous : ClosedKeysContinuous := closedKeysContinuous_of unforgedContinuous
theorem closedWiredContinuous : ClosedWiredContinuous := closedWiredContinuous_of Main.served Main.provides Main.seals unforgedContinuous
theorem closedEngineContinuous : Engined.ClosedEngineContinuous := Engined.closedEngineContinuous_of Main.wireToCoins closedWiredContinuous

end Glaze.Game.AtReals
