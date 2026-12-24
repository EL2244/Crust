import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_mu44 Text.neon neonB 44 (some .signMu) "fastpq_mldsa44_sign_mu_neon"
kernel_part 0 1 sign_mu44.tree_eq sign_mu44.judged
dsa_end sign_mu44 Text.neon neonB 44 (some .signMu) "fastpq_mldsa44_sign_mu_neon"
end PQ.Dsa.neonRan
