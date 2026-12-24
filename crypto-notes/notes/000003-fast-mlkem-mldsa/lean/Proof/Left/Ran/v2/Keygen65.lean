import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_keygen_v2" (dsaJob Dsa.v2 65 (some .keygen))
left_run prepare_sk65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_prepare_sk_v2" (dsaJob Dsa.v2 65 (some .prepareSk))
left_run keygen_prepared65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_keygen_prepared_v2" (dsaJob Dsa.v2 65 (some .keygenPrepared))
left_run prepare_pk65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_prepare_pk_v2" (dsaJob Dsa.v2 65 (some .preparePk))
end PQ.Left.v2
