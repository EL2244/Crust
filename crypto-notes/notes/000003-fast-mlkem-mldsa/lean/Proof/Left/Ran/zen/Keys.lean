import Proof.Left.Targets
import Proof.Sha3.Text.zen
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.zen (kemTable Kem.zenBuild)
left_keys dsaKeys Text.zen (dsaTable Dsa.zen)
left_keys sha3Keys Text.zen (sha3Table Sha3.zen.pair)
left_run absorb Text.zen (sha3Table Sha3.zen.pair) sha3Keys "fastpq_sha3_absorb_zen" (sha3Job false)
left_run squeeze Text.zen (sha3Table Sha3.zen.pair) sha3Keys "fastpq_sha3_squeeze_zen" (sha3Job true)
left_run mu Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa_mu_zen" (dsaJob Dsa.zen 44 none)
end PQ.Left.zen
