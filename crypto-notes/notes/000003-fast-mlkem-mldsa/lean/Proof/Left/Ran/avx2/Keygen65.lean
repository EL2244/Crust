import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_keygen_avx2" (dsaJob Dsa.avx2 65 (some .keygen))
left_run prepare_sk65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_prepare_sk_avx2" (dsaJob Dsa.avx2 65 (some .prepareSk))
left_run keygen_prepared65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_keygen_prepared_avx2" (dsaJob Dsa.avx2 65 (some .keygenPrepared))
left_run prepare_pk65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_prepare_pk_avx2" (dsaJob Dsa.avx2 65 (some .preparePk))
end PQ.Left.avx2
