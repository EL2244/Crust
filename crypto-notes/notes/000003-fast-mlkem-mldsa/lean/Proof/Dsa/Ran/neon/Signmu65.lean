import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_mu65 Text.neon neonB 65 (some .signMu) "fastpq_mldsa65_sign_mu_neon"
kernel_part 0 1 sign_mu65.tree_eq sign_mu65.judged
dsa_end sign_mu65 Text.neon neonB 65 (some .signMu) "fastpq_mldsa65_sign_mu_neon"
end PQ.Dsa.neonRan
