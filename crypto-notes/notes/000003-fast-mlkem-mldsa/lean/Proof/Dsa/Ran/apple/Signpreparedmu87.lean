import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign_prepared_mu87 Text.apple apple 87 (some .signPreparedMu) "fastpq_mldsa87_sign_prepared_mu_apple"
kernel_part 0 1 sign_prepared_mu87.tree_eq sign_prepared_mu87.judged
dsa_end sign_prepared_mu87 Text.apple apple 87 (some .signPreparedMu) "fastpq_mldsa87_sign_prepared_mu_apple"
end PQ.Dsa.appleRan
