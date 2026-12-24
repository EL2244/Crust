import Proof.Left.Targets
import Proof.Sha3.Text.sha3
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.sha3 (kemTable Kem.sha3Build)
left_keys dsaKeys Text.sha3 (dsaTable Dsa.sha3)
left_keys sha3Keys Text.sha3 (sha3Table Sha3.sha3.pair)
left_run absorb Text.sha3 (sha3Table Sha3.sha3.pair) sha3Keys "fastpq_sha3_absorb_sha3" (sha3Job false)
left_run squeeze Text.sha3 (sha3Table Sha3.sha3.pair) sha3Keys "fastpq_sha3_squeeze_sha3" (sha3Job true)
left_run mu Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa_mu_sha3" (dsaJob Dsa.sha3 44 none)
end PQ.Left.sha3
