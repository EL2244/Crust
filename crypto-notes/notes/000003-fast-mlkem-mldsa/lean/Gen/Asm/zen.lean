import Gen.Code.kem_avx512
import Gen.Code.dsa_avx512
import Gen.Code.dsa_avx2
import Gen.Code.dsa_avx512y
import Gen.Code.EdgeX86
import Gen.Code.KeccakAvx512
import Gen.Code.KeccakZen
namespace PQ.Top
open PQ.Code
def zenAsm : List Isa.Core.Program := [kem_avx512, dsa_avx512, dsa_avx2, dsa_avx512y, edge_x86, edge_avx512, keccak_avx512, keccak_zen]
end PQ.Top
