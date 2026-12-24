import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_keygen_apple" (dsaJob Dsa.apple 87 (some .keygen))
left_run prepare_sk87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_prepare_sk_apple" (dsaJob Dsa.apple 87 (some .prepareSk))
left_run keygen_prepared87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_keygen_prepared_apple" (dsaJob Dsa.apple 87 (some .keygenPrepared))
left_run prepare_pk87 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa87_prepare_pk_apple" (dsaJob Dsa.apple 87 (some .preparePk))
end PQ.Left.apple
