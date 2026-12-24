import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared44 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa44_sign_prepared_zen" (dsaJob Dsa.zen 44 (some .signPrepared))
end PQ.Left.zen
