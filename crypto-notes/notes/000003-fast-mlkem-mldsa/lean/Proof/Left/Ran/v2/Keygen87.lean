import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_keygen_v2" (dsaJob Dsa.v2 87 (some .keygen))
left_run prepare_sk87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_prepare_sk_v2" (dsaJob Dsa.v2 87 (some .prepareSk))
left_run keygen_prepared87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_keygen_prepared_v2" (dsaJob Dsa.v2 87 (some .keygenPrepared))
left_run prepare_pk87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_prepare_pk_v2" (dsaJob Dsa.v2 87 (some .preparePk))
end PQ.Left.v2
