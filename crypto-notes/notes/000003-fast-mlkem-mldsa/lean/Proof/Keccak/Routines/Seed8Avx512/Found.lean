import Proof.Keccak.Cert
import Proof.Code.KeccakAvx512
namespace PQ.Keccak.Seed8Avx512
open PQ.Code
keccak_masks_find masks keccak_avx512 "fastpq_keccak_seed8_avx512" 8 8
end PQ.Keccak.Seed8Avx512
