import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa65_keygen_zen" (dsaJob Dsa.zen 65 (some .keygen))
left_run prepare_sk65 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa65_prepare_sk_zen" (dsaJob Dsa.zen 65 (some .prepareSk))
left_run keygen_prepared65 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa65_keygen_prepared_zen" (dsaJob Dsa.zen 65 (some .keygenPrepared))
left_run prepare_pk65 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa65_prepare_pk_zen" (dsaJob Dsa.zen 65 (some .preparePk))
end PQ.Left.zen
