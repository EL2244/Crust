import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_sign_apple" (dsaJob Dsa.apple 65 (some .sign))
end PQ.Left.apple
