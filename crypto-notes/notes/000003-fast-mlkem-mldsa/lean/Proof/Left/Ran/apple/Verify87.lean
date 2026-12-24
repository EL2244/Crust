import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_verify_apple" (dsaJob Dsa.apple 87 (some .verify))
left_run verify_mu87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_verify_mu_apple" (dsaJob Dsa.apple 87 (some .verifyMu))
left_run verify_prepared87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_verify_prepared_apple" (dsaJob Dsa.apple 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_verify_prepared_mu_apple" (dsaJob Dsa.apple 87 (some .verifyPreparedMu))
end PQ.Left.apple
