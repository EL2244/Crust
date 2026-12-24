import Proof.Keccak.Cert
import Proof.Keccak.Routines.FastpqKeccakRoundsApple
namespace PQ.Keccak.FastpqKeccakRoundsAppleFor1
open PQ.Code
keccak_library pieces FastpqKeccakRoundsApple.piece keccak_apple "fastpq_keccak_one136_apple" (oneSig true 176 17 1) (oneWant true 17 1)
end PQ.Keccak.FastpqKeccakRoundsAppleFor1
