import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_keygen_apple" (dsaJob Dsa.apple 44 (some .keygen))
left_run prepare_sk44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_prepare_sk_apple" (dsaJob Dsa.apple 44 (some .prepareSk))
left_run keygen_prepared44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_keygen_prepared_apple" (dsaJob Dsa.apple 44 (some .keygenPrepared))
left_run prepare_pk44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_prepare_pk_apple" (dsaJob Dsa.apple 44 (some .preparePk))
end PQ.Left.apple
