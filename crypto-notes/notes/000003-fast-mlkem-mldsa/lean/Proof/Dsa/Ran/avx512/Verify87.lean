import Proof.Dsa.Ran.avx512.Apart
namespace PQ.Dsa.avx512Ran
dsa_top verify87 Text.avx512 avx512 87 (some .verify) "fastpq_mldsa87_verify_avx512"
dsa_top verify_mu87 Text.avx512 avx512 87 (some .verifyMu) "fastpq_mldsa87_verify_mu_avx512"
dsa_top verify_prepared87 Text.avx512 avx512 87 (some .verifyPrepared) "fastpq_mldsa87_verify_prepared_avx512"
dsa_top verify_prepared_mu87 Text.avx512 avx512 87 (some .verifyPreparedMu) "fastpq_mldsa87_verify_prepared_mu_avx512"
end PQ.Dsa.avx512Ran
