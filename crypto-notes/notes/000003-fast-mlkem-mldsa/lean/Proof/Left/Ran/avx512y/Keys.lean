import Proof.Left.Targets
import Proof.Sha3.Text.avx512y
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.avx512y (kemTable Kem.avx512yBuild)
left_keys dsaKeys Text.avx512y (dsaTable Dsa.avx512y)
left_keys sha3Keys Text.avx512y (sha3Table Sha3.avx512y.pair)
left_run absorb Text.avx512y (sha3Table Sha3.avx512y.pair) sha3Keys "fastpq_sha3_absorb_avx512y" (sha3Job false)
left_run squeeze Text.avx512y (sha3Table Sha3.avx512y.pair) sha3Keys "fastpq_sha3_squeeze_avx512y" (sha3Job true)
left_run mu Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa_mu_avx512y" (dsaJob Dsa.avx512y 44 none)
end PQ.Left.avx512y
