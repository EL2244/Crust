import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_sign_avx2" (dsaJob Dsa.avx2 65 (some .sign))
end PQ.Left.avx2
