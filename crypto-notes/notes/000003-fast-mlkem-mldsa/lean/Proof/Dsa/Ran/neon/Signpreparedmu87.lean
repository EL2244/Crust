import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_prepared_mu87 Text.neon neonB 87 (some .signPreparedMu) "fastpq_mldsa87_sign_prepared_mu_neon"
kernel_part 0 1 sign_prepared_mu87.tree_eq sign_prepared_mu87.judged
dsa_end sign_prepared_mu87 Text.neon neonB 87 (some .signPreparedMu) "fastpq_mldsa87_sign_prepared_mu_neon"
end PQ.Dsa.neonRan
