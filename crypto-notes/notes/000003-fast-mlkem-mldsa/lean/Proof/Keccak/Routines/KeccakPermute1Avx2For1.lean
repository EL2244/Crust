import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute1Avx2
namespace PQ.Keccak.KeccakPermute1Avx2For1
open PQ.Code
keccak_library pieces KeccakPermute1Avx2.piece keccak_avx2 "fastpq_keccak_run1_avx2" (runSig withSpare 56 1 (List.range' 100 25) 1 136) (runWant withSpare 1 (List.range' 100 25) 1 136)
end PQ.Keccak.KeccakPermute1Avx2For1
