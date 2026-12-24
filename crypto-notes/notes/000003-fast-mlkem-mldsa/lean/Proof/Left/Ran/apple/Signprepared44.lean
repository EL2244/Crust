import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_sign_prepared_apple" (dsaJob Dsa.apple 44 (some .signPrepared))
end PQ.Left.apple
