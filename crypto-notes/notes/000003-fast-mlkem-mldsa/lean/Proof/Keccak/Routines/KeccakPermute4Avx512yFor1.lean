import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Avx512y
namespace PQ.Keccak.KeccakPermute4Avx512yFor1
open PQ.Code
keccak_library pieces KeccakPermute4Avx512y.piece keccak_avx512y "fastpq_keccak_run1_avx512y" (runSig (sideBySide 4) 8 1 [] 1 136) (runWant (sideBySide 4) 1 [] 1 136)
end PQ.Keccak.KeccakPermute4Avx512yFor1
