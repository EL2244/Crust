import Proof.Left.Targets
import Proof.Sha3.Text.v2
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.v2 (kemTable Kem.v2Build)
left_keys dsaKeys Text.v2 (dsaTable Dsa.v2)
left_keys sha3Keys Text.v2 (sha3Table Sha3.v2.pair)
left_run absorb Text.v2 (sha3Table Sha3.v2.pair) sha3Keys "fastpq_sha3_absorb_v2" (sha3Job false)
left_run squeeze Text.v2 (sha3Table Sha3.v2.pair) sha3Keys "fastpq_sha3_squeeze_v2" (sha3Job true)
left_run mu Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa_mu_v2" (dsaJob Dsa.v2 44 none)
end PQ.Left.v2
