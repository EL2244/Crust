import Proof.Left.Targets
import Proof.Sha3.Text.apple
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_keys kemKeys Text.apple (kemTable Kem.appleBuild)
left_keys dsaKeys Text.apple (dsaTable Dsa.apple)
left_keys sha3Keys Text.apple (sha3Table Sha3.apple.pair)
left_run absorb Text.apple (sha3Table Sha3.apple.pair) sha3Keys "fastpq_sha3_absorb_apple" (sha3Job false)
left_run squeeze Text.apple (sha3Table Sha3.apple.pair) sha3Keys "fastpq_sha3_squeeze_apple" (sha3Job true)
left_run mu Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa_mu_apple" (dsaJob Dsa.apple 44 none)
end PQ.Left.apple
