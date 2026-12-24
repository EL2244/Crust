import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute1Avx512
namespace PQ.Keccak.KeccakPermute1Avx512For1
open PQ.Code
keccak_library pieces KeccakPermute1Avx512.piece keccak_avx512 "fastpq_keccak_run1_avx512" (runSig (sideBySide 8) 8 1 [] 1 136) (runWant (sideBySide 8) 1 [] 1 136)
end PQ.Keccak.KeccakPermute1Avx512For1
