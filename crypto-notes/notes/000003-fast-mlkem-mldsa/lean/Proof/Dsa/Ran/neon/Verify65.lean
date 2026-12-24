import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_top verify65 Text.neon neonB 65 (some .verify) "fastpq_mldsa65_verify_neon"
dsa_top verify_mu65 Text.neon neonB 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_neon"
dsa_top verify_prepared65 Text.neon neonB 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_neon"
dsa_top verify_prepared_mu65 Text.neon neonB 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_neon"
end PQ.Dsa.neonRan
