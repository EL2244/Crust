import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_verify_apple" (dsaJob Dsa.apple 65 (some .verify))
left_run verify_mu65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_verify_mu_apple" (dsaJob Dsa.apple 65 (some .verifyMu))
left_run verify_prepared65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_verify_prepared_apple" (dsaJob Dsa.apple 65 (some .verifyPrepared))
left_run verify_prepared_mu65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_verify_prepared_mu_apple" (dsaJob Dsa.apple 65 (some .verifyPreparedMu))
end PQ.Left.apple
