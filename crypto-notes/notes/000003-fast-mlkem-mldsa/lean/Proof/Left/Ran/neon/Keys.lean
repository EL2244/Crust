import Proof.Left.Targets
import Proof.Sha3.Text.neon
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.neon (kemTable Kem.neonBuild)
left_keys dsaKeys Text.neon (dsaTable Dsa.neonB)
left_keys sha3Keys Text.neon (sha3Table Sha3.neon.pair)
left_run absorb Text.neon (sha3Table Sha3.neon.pair) sha3Keys "fastpq_sha3_absorb_neon" (sha3Job false)
left_run squeeze Text.neon (sha3Table Sha3.neon.pair) sha3Keys "fastpq_sha3_squeeze_neon" (sha3Job true)
left_run mu Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa_mu_neon" (dsaJob Dsa.neonB 44 none)
end PQ.Left.neon
