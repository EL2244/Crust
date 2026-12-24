import MoulinTables.Proof.ToStandardTwo
import Fips204.FromKeyOnly
import MoulinTables.MainFine
/-! # From the game to the standard's algorithms: the theorems -/
namespace MoulinTables.Main
theorem endAtStandard : EndAtStandard := MoulinTables.endAtStandard Fips204.Main.fromKeyOnly
theorem engineToStandard : Run.EngineToStandard := Run.engineToStandard Fips204.Main.keyOnlySize endAtStandard onEngine MainFine.fineOnEngine
theorem endAtStandardTwo : Two.EndAtStandard := Two.endAtStandard Fips204.Main.fromKeyOnly
theorem engineToStandardTwo : Two.Run.EngineToStandard := Two.Run.engineToStandard Fips204.Main.keyOnlySize endAtStandardTwo onEngineTwo MainFine.fineOnEngineTwo
end MoulinTables.Main
