import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared44 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa44_sign_prepared_v2" (dsaJob Dsa.v2 44 (some .signPrepared))
end PQ.Left.v2
