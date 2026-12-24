import Proof.Dsa.Ran.avx2.Apart
namespace PQ.Dsa.avx2Ran
dsa_top verify87 Text.avx2 avx2 87 (some .verify) "fastpq_mldsa87_verify_avx2"
dsa_top verify_mu87 Text.avx2 avx2 87 (some .verifyMu) "fastpq_mldsa87_verify_mu_avx2"
dsa_top verify_prepared87 Text.avx2 avx2 87 (some .verifyPrepared) "fastpq_mldsa87_verify_prepared_avx2"
dsa_top verify_prepared_mu87 Text.avx2 avx2 87 (some .verifyPreparedMu) "fastpq_mldsa87_verify_prepared_mu_avx2"
end PQ.Dsa.avx2Ran
