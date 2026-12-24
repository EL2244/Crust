import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_mu87 Text.neon neonB 87 (some .signMu) "fastpq_mldsa87_sign_mu_neon"
kernel_part 0 1 sign_mu87.tree_eq sign_mu87.judged
dsa_end sign_mu87 Text.neon neonB 87 (some .signMu) "fastpq_mldsa87_sign_mu_neon"
end PQ.Dsa.neonRan
