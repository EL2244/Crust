import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared_mu87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_sign_prepared_mu_apple" (dsaJob Dsa.apple 87 (some .signPreparedMu))
end PQ.Left.apple
