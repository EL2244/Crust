import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_keygen_neon" (dsaJob Dsa.neonB 44 (some .keygen))
left_run prepare_sk44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_prepare_sk_neon" (dsaJob Dsa.neonB 44 (some .prepareSk))
left_run keygen_prepared44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_keygen_prepared_neon" (dsaJob Dsa.neonB 44 (some .keygenPrepared))
left_run prepare_pk44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_prepare_pk_neon" (dsaJob Dsa.neonB 44 (some .preparePk))
end PQ.Left.neon
