import RecursiveGate.ParallelTest
import tools.Advice
/-! The test parameters and the shapes of the 81 kB variant, with 112 values in a lane of Derive. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables
def testCfg : CompiledCircuits.Cfg := ⟨1, 4, 12, 0, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 16, 4, 3⟩
def setting (_ : String) : IO (CompiledCircuits.Cfg × Shp) := pure (testCfg, { shpBuilt with lb := 112, ok := by decide })
end Tools
