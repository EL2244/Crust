import Gen.Code.kem_avx2
import Gen.Code.dsa_avx2
import Gen.Code.dsa_avx512y
import Gen.Code.EdgeX86
import Gen.Code.KeccakAvx2
namespace PQ.Top
open PQ.Code
def avx2Asm : List Isa.Core.Program := [kem_avx2, dsa_avx2, dsa_avx512y, edge_x86, edge_avx512, keccak_avx2]
end PQ.Top
