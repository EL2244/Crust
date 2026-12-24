import Proof.Keccak.Cert
import Proof.Code.KeccakAvx512
namespace PQ.Keccak.Seed4Avx512
open PQ.Code
keccak_masks_find masks keccak_avx512 "fastpq_keccak_seed4_avx512" 8 4
end PQ.Keccak.Seed4Avx512
