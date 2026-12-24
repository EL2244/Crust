import Proof.Left.Targets
import Proof.Sha3.Text.avx512
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.avx512 (kemTable Kem.avx512Build)
left_keys dsaKeys Text.avx512 (dsaTable Dsa.avx512)
left_keys sha3Keys Text.avx512 (sha3Table Sha3.avx512.pair)
left_run absorb Text.avx512 (sha3Table Sha3.avx512.pair) sha3Keys "fastpq_sha3_absorb_avx512" (sha3Job false)
left_run squeeze Text.avx512 (sha3Table Sha3.avx512.pair) sha3Keys "fastpq_sha3_squeeze_avx512" (sha3Job true)
left_run mu Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa_mu_avx512" (dsaJob Dsa.avx512 44 none)
end PQ.Left.avx512
