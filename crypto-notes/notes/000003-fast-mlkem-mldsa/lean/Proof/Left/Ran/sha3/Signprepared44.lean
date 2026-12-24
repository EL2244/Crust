import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_sign_prepared_sha3" (dsaJob Dsa.sha3 44 (some .signPrepared))
end PQ.Left.sha3
