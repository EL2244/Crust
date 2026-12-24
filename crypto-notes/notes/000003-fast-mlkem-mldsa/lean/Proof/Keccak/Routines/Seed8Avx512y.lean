import Proof.Keccak.Cert
import Proof.Code.KeccakAvx512y
namespace PQ.Keccak.Seed8Avx512y
open PQ.Code
keccak_masks_find masks keccak_avx512y "fastpq_keccak_seed8_avx512y" 4 8
kernel_part 0 1 masks.rate0.checked masks.rate72.checked masks.rate136.checked masks.rate168.checked
keccak_masks_end masks keccak_avx512y "fastpq_keccak_seed8_avx512y" 4 8
theorem holds : Seeds keccak_avx512y "fastpq_keccak_seed8_avx512y" 4 8 := masks.holds
end PQ.Keccak.Seed8Avx512y
