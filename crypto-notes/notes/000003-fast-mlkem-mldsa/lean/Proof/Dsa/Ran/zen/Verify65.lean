import Proof.Dsa.Ran.zen.Apart
namespace PQ.Dsa.zenRan
dsa_top verify65 Text.zen zen 65 (some .verify) "fastpq_mldsa65_verify_zen"
dsa_top verify_mu65 Text.zen zen 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_zen"
dsa_top verify_prepared65 Text.zen zen 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_zen"
dsa_top verify_prepared_mu65 Text.zen zen 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_zen"
end PQ.Dsa.zenRan
