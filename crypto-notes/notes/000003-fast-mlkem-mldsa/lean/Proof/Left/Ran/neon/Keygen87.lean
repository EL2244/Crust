import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen87 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa87_keygen_neon" (dsaJob Dsa.neonB 87 (some .keygen))
left_run prepare_sk87 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa87_prepare_sk_neon" (dsaJob Dsa.neonB 87 (some .prepareSk))
left_run keygen_prepared87 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa87_keygen_prepared_neon" (dsaJob Dsa.neonB 87 (some .keygenPrepared))
left_run prepare_pk87 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa87_prepare_pk_neon" (dsaJob Dsa.neonB 87 (some .preparePk))
end PQ.Left.neon
