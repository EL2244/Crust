import Sylvanite.Spec.Math.Numbers.Sizes
import Sylvanite.Proof.Math.Numbers.SizeRow
import Sylvanite.Proof.Math.Protocol.Instances
/-! The sizes of SPEC 2.2. Written by tools/gen/sizes.py from params/suites.json. -/
namespace Sylvanite.Suites
open Nizk Consts

set_option maxRecDepth 4000 in
theorem P192T_sizes : HasSizes consts_P192T cl_P192T keyCfg_P192T size_P192T :=
  hasSizes P192T_fits P192T_proofFits [0, 512, 1024, 2048, 2560, 3072, 4096, 4608, 5120, 6144, 7168, 8192, 8704, 9216, 10240, 10752, 11264, 12288, 12800, 13312, 14336, 15360]
    [0, 2048, 4096, 8192, 10240, 12288, 16384, 18432, 20480, 24576, 28672, 32768, 34816, 36864, 40960, 43008, 45056, 49152, 51200, 53248, 57344, 61440]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem V192_sizes : HasSizes consts_V192 cl_V192 keyCfg_V192 size_V192 :=
  hasSizes V192_fits V192_proofFits [0, 512, 1024, 2048, 2560, 3072, 4096, 4608, 5120, 6144, 6656, 7168, 8192, 8704, 9216, 10240, 10752, 11264, 12288, 12800, 13312, 14336, 14848, 15360]
    [0, 2048, 4096, 6144, 8192, 10240, 12288, 16384, 18432, 20480, 24576, 26624, 28672, 32768, 34816, 36864, 40960, 43008, 45056, 49152, 51200, 53248, 57344, 59392, 61440]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem V192T_sizes : HasSizes consts_V192T cl_V192T keyCfg_V192T size_V192T :=
  hasSizes V192T_fits V192T_proofFits [0, 512, 1024, 1536, 2048, 2560, 3072, 4096, 4608, 5120, 6144, 6656, 7168, 8192, 8704, 9216, 10240, 10752, 11264, 12288, 12800, 13312, 14336, 14848, 15360]
    [0, 2048, 4096, 6144, 8192, 10240, 12288, 16384, 18432, 20480, 24576, 26624, 28672, 32768, 34816, 36864, 40960, 43008, 45056, 49152, 51200, 53248, 57344, 59392, 61440]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem B192_sizes : HasSizes consts_B192 cl_B192 keyCfg_B192 size_B192 :=
  hasSizes B192_fits B192_proofFits [0, 512, 1024, 1536, 2048, 2560, 3072, 4096, 4608, 5120, 5632, 6144, 6656, 7168, 8192, 8704, 9216, 9728, 10240, 10752, 11264, 12288, 12800, 13312, 14336, 14848, 15360]
    [0, 2048, 4096, 6144, 8192, 10240, 12288, 16384, 18432, 20480, 24576, 26624, 28672, 32768, 34816, 36864, 40960, 43008, 45056, 49152, 51200, 53248, 57344, 59392, 61440]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The proved numbers, for tools/consts/check.py. -/
def sizesText : List (String × List (String × ℕ)) :=
  [("P192T", size_P192T.text), ("V192", size_V192.text), ("V192T", size_V192T.text), ("B192", size_B192.text)]

end Sylvanite.Suites
