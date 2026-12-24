import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_sign_prepared_v2" (dsaJob Dsa.v2 87 (some .signPrepared))
end PQ.Left.v2
