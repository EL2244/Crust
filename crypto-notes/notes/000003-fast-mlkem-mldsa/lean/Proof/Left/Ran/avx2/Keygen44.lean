import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_keygen_avx2" (dsaJob Dsa.avx2 44 (some .keygen))
left_run prepare_sk44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_prepare_sk_avx2" (dsaJob Dsa.avx2 44 (some .prepareSk))
left_run keygen_prepared44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_keygen_prepared_avx2" (dsaJob Dsa.avx2 44 (some .keygenPrepared))
left_run prepare_pk44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_prepare_pk_avx2" (dsaJob Dsa.avx2 44 (some .preparePk))
end PQ.Left.avx2
