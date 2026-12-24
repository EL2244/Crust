import Proof.Keccak.Cert
import Proof.Keccak.Routines.Seed8Avx512.Part0
import Proof.Keccak.Routines.Seed8Avx512.Part1
import Proof.Keccak.Routines.Seed8Avx512.Part2
import Proof.Keccak.Routines.Seed8Avx512.Part3
namespace PQ.Keccak.Seed8Avx512
open PQ.Code
keccak_masks_end masks keccak_avx512 "fastpq_keccak_seed8_avx512" 8 8
theorem holds : Seeds keccak_avx512 "fastpq_keccak_seed8_avx512" 8 8 := masks.holds
end PQ.Keccak.Seed8Avx512
