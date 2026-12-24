import Faest.Spec.Tables.T128_11_7
import Faest.Spec.Tables.T128_17_8
import Faest.Spec.Tables.T192_16_12
import Faest.Spec.Tables.T192_16_8
import Faest.Spec.Tables.T192_24_8
import Faest.Spec.Tables.T192_25_8
import Faest.Spec.Tables.T256_22_6
import Faest.Spec.Tables.T256_33_8
namespace Faest

def ParamSet.rawTables : ParamSet → RawTables
  | .f128s => t128_11_7
  | .f128f => t128_17_8
  | .f192s => t192_16_12
  | .f192f => t192_24_8
  | .f256s => t256_22_6
  | .f256f => t256_33_8
  | .em128s => t128_11_7
  | .em128f => t128_17_8
  | .em192s => t192_16_8
  | .em192f => t192_25_8
  | .em256s => t256_22_6
  | .em256f => t256_33_8

/-- The regenerated tables for a parameter set. -/
def ParamSet.regenTables (s : ParamSet) : Tables s.params := s.rawTables.toTables _

end Faest
