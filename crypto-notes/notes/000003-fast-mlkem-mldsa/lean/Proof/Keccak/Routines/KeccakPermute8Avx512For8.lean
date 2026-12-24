import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute8Avx512
namespace PQ.Keccak.KeccakPermute8Avx512For8
open PQ.Code
keccak_library pieces KeccakPermute8Avx512.piece keccak_avx512 "fastpq_keccak_run8_avx512" (runSig (sideBySide 8) 8 8 [] 1 136) (runWant (sideBySide 8) 8 [] 1 136)
end PQ.Keccak.KeccakPermute8Avx512For8
