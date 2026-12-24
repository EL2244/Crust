import Proof.Dsa.Ran.avx2.Apart
namespace PQ.Dsa.avx2Ran
dsa_top verify65 Text.avx2 avx2 65 (some .verify) "fastpq_mldsa65_verify_avx2"
dsa_top verify_mu65 Text.avx2 avx2 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_avx2"
dsa_top verify_prepared65 Text.avx2 avx2 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_avx2"
dsa_top verify_prepared_mu65 Text.avx2 avx2 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_avx2"
end PQ.Dsa.avx2Ran
