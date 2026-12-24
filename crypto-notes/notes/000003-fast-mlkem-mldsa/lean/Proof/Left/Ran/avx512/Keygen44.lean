import Proof.Left.Ran.avx512.Keys
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_keygen_avx512" (dsaJob Dsa.avx512 44 (some .keygen))
left_run prepare_sk44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_prepare_sk_avx512" (dsaJob Dsa.avx512 44 (some .prepareSk))
left_run keygen_prepared44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_keygen_prepared_avx512" (dsaJob Dsa.avx512 44 (some .keygenPrepared))
left_run prepare_pk44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_prepare_pk_avx512" (dsaJob Dsa.avx512 44 (some .preparePk))
end PQ.Left.avx512
