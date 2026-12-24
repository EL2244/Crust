import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_top verify65 Text.sha3 sha3 65 (some .verify) "fastpq_mldsa65_verify_sha3"
dsa_top verify_mu65 Text.sha3 sha3 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_sha3"
dsa_top verify_prepared65 Text.sha3 sha3 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_sha3"
dsa_top verify_prepared_mu65 Text.sha3 sha3 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_sha3"
end PQ.Dsa.sha3Ran
