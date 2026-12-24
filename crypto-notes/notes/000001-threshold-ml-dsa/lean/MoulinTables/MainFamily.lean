import MoulinTables.Main
import MoulinTables.Proof.Engine.Family

/-! # Frazil on the engine, with seeds on one family: the theorems -/
namespace MoulinTables.Main

theorem unseeded : Run.Unseeded := Run.Family.unseeded
theorem toAllSets : Run.ToAllSets := Run.Family.toAllSets
theorem onFamily : Run.UnforgeableOnFamily := Run.Family.unforgeableOnFamily onEngine

end MoulinTables.Main
