import Gen.Code.dsa_neon
import Gen.Code.dsa_sample_neon
import Gen.Code.dsa_wide
import Gen.Code.dsa_windows
import Gen.Code.EdgeA64
import Gen.Code.KeccakApple
import Gen.Code.KeccakNeon
import Gen.Code.KeccakSha3
import Gen.Code.KeccakV2
import Gen.Code.kem_neon
import Gen.Code.dsa_avx2
import Gen.Code.dsa_avx512
import Gen.Code.dsa_avx512y
import Gen.Code.EdgeX86
import Gen.Code.KeccakAvx2
import Gen.Code.KeccakAvx512
import Gen.Code.KeccakAvx512y
import Gen.Code.KeccakZen
import Gen.Code.kem_avx2
import Gen.Code.kem_avx512
import Gen.Code.kem_avx512y
namespace PQ.Top
open PQ.Code
def x86Files : List Isa.Core.Program := [dsa_avx2, dsa_avx512, dsa_avx512y, edge_avx512, edge_x86, keccak_avx2, keccak_avx512, keccak_avx512y, keccak_zen, kem_avx2, kem_avx512, kem_avx512y]
def a64Files : List Isa.Core.Program := [dsa_neon, dsa_sample_neon, dsa_wide, dsa_windows, edge_a64, keccak_apple, keccak_neon, keccak_sha3, keccak_v2, kem_neon]
end PQ.Top
