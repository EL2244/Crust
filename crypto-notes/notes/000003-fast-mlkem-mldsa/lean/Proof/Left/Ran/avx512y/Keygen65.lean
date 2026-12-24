import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa65_keygen_avx512y" (dsaJob Dsa.avx512y 65 (some .keygen))
left_run prepare_sk65 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa65_prepare_sk_avx512y" (dsaJob Dsa.avx512y 65 (some .prepareSk))
left_run keygen_prepared65 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa65_keygen_prepared_avx512y" (dsaJob Dsa.avx512y 65 (some .keygenPrepared))
left_run prepare_pk65 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa65_prepare_pk_avx512y" (dsaJob Dsa.avx512y 65 (some .preparePk))
end PQ.Left.avx512y
