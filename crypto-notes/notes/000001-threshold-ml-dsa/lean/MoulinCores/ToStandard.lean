import MoulinCores.Proof.ToStandard
import Fips204.FromKeyOnly
/-! # From the game to the standard's algorithms: the theorems -/
namespace MoulinCores.Main
theorem endAtStandard : EndAtStandard := MoulinCores.endAtStandard Fips204.Main.fromKeyOnly
theorem engineToStandard : Run.EngineToStandard := Run.engineToStandard Fips204.Main.fromKeyOnly Fips204.Main.keyOnlySize
end MoulinCores.Main
