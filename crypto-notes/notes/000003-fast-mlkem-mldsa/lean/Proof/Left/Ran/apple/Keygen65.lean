import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_keygen_apple" (dsaJob Dsa.apple 65 (some .keygen))
left_run prepare_sk65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_prepare_sk_apple" (dsaJob Dsa.apple 65 (some .prepareSk))
left_run keygen_prepared65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_keygen_prepared_apple" (dsaJob Dsa.apple 65 (some .keygenPrepared))
left_run prepare_pk65 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa65_prepare_pk_apple" (dsaJob Dsa.apple 65 (some .preparePk))
end PQ.Left.apple
