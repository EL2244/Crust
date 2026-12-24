import Proof.Keccak.Cert
import Proof.Keccak.Routines.Seed4Avx512.Part0
import Proof.Keccak.Routines.Seed4Avx512.Part1
import Proof.Keccak.Routines.Seed4Avx512.Part2
import Proof.Keccak.Routines.Seed4Avx512.Part3
namespace PQ.Keccak.Seed4Avx512
open PQ.Code
keccak_masks_end masks keccak_avx512 "fastpq_keccak_seed4_avx512" 8 4
theorem holds : Seeds keccak_avx512 "fastpq_keccak_seed4_avx512" 8 4 := masks.holds
end PQ.Keccak.Seed4Avx512
