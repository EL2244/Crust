import Proof.Left.Targets
import Proof.Sha3.Text.avx2
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.avx2 (kemTable Kem.avx2Build)
left_keys dsaKeys Text.avx2 (dsaTable Dsa.avx2)
left_keys sha3Keys Text.avx2 (sha3Table Sha3.avx2.pair)
left_run absorb Text.avx2 (sha3Table Sha3.avx2.pair) sha3Keys "fastpq_sha3_absorb_avx2" (sha3Job false)
left_run squeeze Text.avx2 (sha3Table Sha3.avx2.pair) sha3Keys "fastpq_sha3_squeeze_avx2" (sha3Job true)
left_run mu Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa_mu_avx2" (dsaJob Dsa.avx2 44 none)
end PQ.Left.avx2
