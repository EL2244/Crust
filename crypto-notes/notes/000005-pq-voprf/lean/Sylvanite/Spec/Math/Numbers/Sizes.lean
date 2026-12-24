import Sylvanite.Spec.Math.Numbers.SizeRow
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
/-! The sizes of SPEC 2.2. Written by tools/gen/sizes.py from params/suites.json. -/
namespace Sylvanite.Suites
open Nizk Consts

def size_P192T : SizeRow := ⟨28824, 51277, 52224, 5664, 28522, 29464, 34186, 35128, 83, 81050⟩

def size_V192 : SizeRow := ⟨291896, 123576, 124672, 18368, 43956, 44992, 62324, 63360, 139, 416570⟩

def size_V192T : SizeRow := ⟨476216, 181480, 182576, 18368, 50880, 51968, 69248, 70336, 139, 658794⟩

def size_B192 : SizeRow := ⟨540728, 172480, 173576, 91392, 91517, 92720, 182909, 184112, 2629, 714306⟩

end Sylvanite.Suites
