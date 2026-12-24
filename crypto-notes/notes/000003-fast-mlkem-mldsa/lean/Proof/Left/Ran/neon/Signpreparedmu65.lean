import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared_mu65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_sign_prepared_mu_neon" (dsaJob Dsa.neonB 65 (some .signPreparedMu))
end PQ.Left.neon
