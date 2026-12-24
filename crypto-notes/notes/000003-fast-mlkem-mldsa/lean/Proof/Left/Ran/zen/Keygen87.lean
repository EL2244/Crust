import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_keygen_zen" (dsaJob Dsa.zen 87 (some .keygen))
left_run prepare_sk87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_prepare_sk_zen" (dsaJob Dsa.zen 87 (some .prepareSk))
left_run keygen_prepared87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_keygen_prepared_zen" (dsaJob Dsa.zen 87 (some .keygenPrepared))
left_run prepare_pk87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_prepare_pk_zen" (dsaJob Dsa.zen 87 (some .preparePk))
end PQ.Left.zen
