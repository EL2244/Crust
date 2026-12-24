import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx512
namespace PQ.Keccak.KeccakPermute4Avx512For4
open PQ.Code
keccak_library pieces KeccakPermute4Avx512.piece keccak_avx512 "fastpq_keccak_run4_avx512" (runSig (sideBySide 8) 8 4 [] 1 136) (runWant (sideBySide 8) 4 [] 1 136)
end PQ.Keccak.KeccakPermute4Avx512For4
