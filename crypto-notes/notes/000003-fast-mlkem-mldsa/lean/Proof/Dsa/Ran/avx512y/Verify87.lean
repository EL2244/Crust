import Proof.Dsa.Ran.avx512y.Apart
namespace PQ.Dsa.avx512yRan
dsa_top verify87 Text.avx512y avx512y 87 (some .verify) "fastpq_mldsa87_verify_avx512y"
dsa_top verify_mu87 Text.avx512y avx512y 87 (some .verifyMu) "fastpq_mldsa87_verify_mu_avx512y"
dsa_top verify_prepared87 Text.avx512y avx512y 87 (some .verifyPrepared) "fastpq_mldsa87_verify_prepared_avx512y"
dsa_top verify_prepared_mu87 Text.avx512y avx512y 87 (some .verifyPreparedMu) "fastpq_mldsa87_verify_prepared_mu_avx512y"
end PQ.Dsa.avx512yRan
