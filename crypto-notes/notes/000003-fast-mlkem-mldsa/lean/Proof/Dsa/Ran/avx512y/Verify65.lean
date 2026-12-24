import Proof.Dsa.Ran.avx512y.Apart
namespace PQ.Dsa.avx512yRan
dsa_top verify65 Text.avx512y avx512y 65 (some .verify) "fastpq_mldsa65_verify_avx512y"
dsa_top verify_mu65 Text.avx512y avx512y 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_avx512y"
dsa_top verify_prepared65 Text.avx512y avx512y 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_avx512y"
dsa_top verify_prepared_mu65 Text.avx512y avx512y 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_avx512y"
end PQ.Dsa.avx512yRan
