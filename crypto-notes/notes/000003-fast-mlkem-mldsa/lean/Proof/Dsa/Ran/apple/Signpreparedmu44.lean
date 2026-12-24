import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign_prepared_mu44 Text.apple apple 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_apple"
kernel_part 0 1 sign_prepared_mu44.tree_eq sign_prepared_mu44.judged
dsa_end sign_prepared_mu44 Text.apple apple 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_apple"
end PQ.Dsa.appleRan
