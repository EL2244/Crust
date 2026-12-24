import Proof.Dsa.Ran.avx2.Apart
namespace PQ.Dsa.avx2Ran
dsa_top verify44 Text.avx2 avx2 44 (some .verify) "fastpq_mldsa44_verify_avx2"
dsa_top verify_mu44 Text.avx2 avx2 44 (some .verifyMu) "fastpq_mldsa44_verify_mu_avx2"
dsa_top verify_prepared44 Text.avx2 avx2 44 (some .verifyPrepared) "fastpq_mldsa44_verify_prepared_avx2"
dsa_top verify_prepared_mu44 Text.avx2 avx2 44 (some .verifyPreparedMu) "fastpq_mldsa44_verify_prepared_mu_avx2"
end PQ.Dsa.avx2Ran
