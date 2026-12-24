import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_keygen_avx512y" (dsaJob Dsa.avx512y 87 (some .keygen))
left_run prepare_sk87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_prepare_sk_avx512y" (dsaJob Dsa.avx512y 87 (some .prepareSk))
left_run keygen_prepared87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_keygen_prepared_avx512y" (dsaJob Dsa.avx512y 87 (some .keygenPrepared))
left_run prepare_pk87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_prepare_pk_avx512y" (dsaJob Dsa.avx512y 87 (some .preparePk))
end PQ.Left.avx512y
