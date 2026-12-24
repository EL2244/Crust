import Proof.Dsa.Ran.avx512.Apart
namespace PQ.Dsa.avx512Ran
dsa_top verify44 Text.avx512 avx512 44 (some .verify) "fastpq_mldsa44_verify_avx512"
dsa_top verify_mu44 Text.avx512 avx512 44 (some .verifyMu) "fastpq_mldsa44_verify_mu_avx512"
dsa_top verify_prepared44 Text.avx512 avx512 44 (some .verifyPrepared) "fastpq_mldsa44_verify_prepared_avx512"
dsa_top verify_prepared_mu44 Text.avx512 avx512 44 (some .verifyPreparedMu) "fastpq_mldsa44_verify_prepared_mu_avx512"
end PQ.Dsa.avx512Ran
