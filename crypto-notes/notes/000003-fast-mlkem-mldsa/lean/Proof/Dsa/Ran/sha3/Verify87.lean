import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_top verify87 Text.sha3 sha3 87 (some .verify) "fastpq_mldsa87_verify_sha3"
dsa_top verify_mu87 Text.sha3 sha3 87 (some .verifyMu) "fastpq_mldsa87_verify_mu_sha3"
dsa_top verify_prepared87 Text.sha3 sha3 87 (some .verifyPrepared) "fastpq_mldsa87_verify_prepared_sha3"
dsa_top verify_prepared_mu87 Text.sha3 sha3 87 (some .verifyPreparedMu) "fastpq_mldsa87_verify_prepared_mu_sha3"
end PQ.Dsa.sha3Ran
