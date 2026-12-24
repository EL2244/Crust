import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_top verify44 Text.neon neonB 44 (some .verify) "fastpq_mldsa44_verify_neon"
dsa_top verify_mu44 Text.neon neonB 44 (some .verifyMu) "fastpq_mldsa44_verify_mu_neon"
dsa_top verify_prepared44 Text.neon neonB 44 (some .verifyPrepared) "fastpq_mldsa44_verify_prepared_neon"
dsa_top verify_prepared_mu44 Text.neon neonB 44 (some .verifyPreparedMu) "fastpq_mldsa44_verify_prepared_mu_neon"
end PQ.Dsa.neonRan
