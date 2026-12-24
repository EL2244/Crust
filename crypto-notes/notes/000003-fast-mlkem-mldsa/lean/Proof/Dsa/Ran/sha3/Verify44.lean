import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_top verify44 Text.sha3 sha3 44 (some .verify) "fastpq_mldsa44_verify_sha3"
dsa_top verify_mu44 Text.sha3 sha3 44 (some .verifyMu) "fastpq_mldsa44_verify_mu_sha3"
dsa_top verify_prepared44 Text.sha3 sha3 44 (some .verifyPrepared) "fastpq_mldsa44_verify_prepared_sha3"
dsa_top verify_prepared_mu44 Text.sha3 sha3 44 (some .verifyPreparedMu) "fastpq_mldsa44_verify_prepared_mu_sha3"
end PQ.Dsa.sha3Ran
