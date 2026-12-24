import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_keygen_sha3" (dsaJob Dsa.sha3 44 (some .keygen))
left_run prepare_sk44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_prepare_sk_sha3" (dsaJob Dsa.sha3 44 (some .prepareSk))
left_run keygen_prepared44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_keygen_prepared_sha3" (dsaJob Dsa.sha3 44 (some .keygenPrepared))
left_run prepare_pk44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_prepare_pk_sha3" (dsaJob Dsa.sha3 44 (some .preparePk))
end PQ.Left.sha3
