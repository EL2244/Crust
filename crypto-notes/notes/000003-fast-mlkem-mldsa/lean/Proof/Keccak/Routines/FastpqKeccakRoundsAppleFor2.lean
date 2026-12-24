import Proof.Keccak.Cert
import Proof.Keccak.Routines.FastpqKeccakRoundsApple
namespace PQ.Keccak.FastpqKeccakRoundsAppleFor2
open PQ.Code
keccak_library pieces FastpqKeccakRoundsApple.piece keccak_apple "fastpq_keccak_run2_apple" (runSig (apple) 176 2 [] 1 136) (runWant (apple) 2 [] 1 136)
end PQ.Keccak.FastpqKeccakRoundsAppleFor2
