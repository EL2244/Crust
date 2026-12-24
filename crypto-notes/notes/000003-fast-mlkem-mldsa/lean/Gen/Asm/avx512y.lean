import Gen.Code.kem_avx512y
import Gen.Code.dsa_avx512y
import Gen.Code.dsa_avx2
import Gen.Code.EdgeX86
import Gen.Code.KeccakAvx512y
namespace PQ.Top
open PQ.Code
def avx512yAsm : List Isa.Core.Program := [kem_avx512y, dsa_avx512y, dsa_avx2, edge_x86, edge_avx512, keccak_avx512y]
end PQ.Top
