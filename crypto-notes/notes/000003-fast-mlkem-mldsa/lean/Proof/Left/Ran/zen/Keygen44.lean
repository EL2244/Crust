import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa44_keygen_zen" (dsaJob Dsa.zen 44 (some .keygen))
left_run prepare_sk44 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa44_prepare_sk_zen" (dsaJob Dsa.zen 44 (some .prepareSk))
left_run keygen_prepared44 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa44_keygen_prepared_zen" (dsaJob Dsa.zen 44 (some .keygenPrepared))
left_run prepare_pk44 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa44_prepare_pk_zen" (dsaJob Dsa.zen 44 (some .preparePk))
end PQ.Left.zen
