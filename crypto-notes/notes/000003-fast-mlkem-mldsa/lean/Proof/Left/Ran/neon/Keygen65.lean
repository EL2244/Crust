import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_keygen_neon" (dsaJob Dsa.neonB 65 (some .keygen))
left_run prepare_sk65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_prepare_sk_neon" (dsaJob Dsa.neonB 65 (some .prepareSk))
left_run keygen_prepared65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_keygen_prepared_neon" (dsaJob Dsa.neonB 65 (some .keygenPrepared))
left_run prepare_pk65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_prepare_pk_neon" (dsaJob Dsa.neonB 65 (some .preparePk))
end PQ.Left.neon
