import Gen.Code.kem_neon
import Gen.Code.dsa_neon
import Gen.Code.dsa_sample_neon
import Gen.Code.dsa_wide
import Gen.Code.dsa_windows
import Gen.Code.EdgeA64
import Gen.Code.KeccakV2
namespace PQ.Top
open PQ.Code
def v2Asm : List Isa.Core.Program := [kem_neon, dsa_neon, dsa_sample_neon, dsa_wide, dsa_windows, edge_a64, keccak_v2]
end PQ.Top
