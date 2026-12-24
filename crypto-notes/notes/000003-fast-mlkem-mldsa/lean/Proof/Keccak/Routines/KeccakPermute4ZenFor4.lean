import Proof.Keccak.Cert
import Proof.Keccak.Routines.KeccakPermute4Zen
namespace PQ.Keccak.KeccakPermute4ZenFor4
open PQ.Code
keccak_library pieces KeccakPermute4Zen.piece keccak_zen "fastpq_keccak_run4_zen" (runSig (sideBySide 8) 8 4 [] 1 136) (runWant (sideBySide 8) 4 [] 1 136)
end PQ.Keccak.KeccakPermute4ZenFor4
