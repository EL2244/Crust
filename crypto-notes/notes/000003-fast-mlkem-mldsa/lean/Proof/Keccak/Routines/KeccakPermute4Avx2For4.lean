import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx2
namespace PQ.Keccak.KeccakPermute4Avx2For4
open PQ.Code
keccak_library pieces KeccakPermute4Avx2.piece keccak_avx2 "fastpq_keccak_run4_avx2" (runSig (sideBySide 4) 8 4 [] 1 136) (runWant (sideBySide 4) 4 [] 1 136)
end PQ.Keccak.KeccakPermute4Avx2For4
