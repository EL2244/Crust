import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute8Zen
namespace PQ.Keccak.KeccakPermute8ZenFor8
open PQ.Code
keccak_library pieces KeccakPermute8Zen.piece keccak_zen "fastpq_keccak_run8_zen" (runSig (sideBySide 8) 8 8 [] 1 136) (runWant (sideBySide 8) 8 [] 1 136)
end PQ.Keccak.KeccakPermute8ZenFor8
