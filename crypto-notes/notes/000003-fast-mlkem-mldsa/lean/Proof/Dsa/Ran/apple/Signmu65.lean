import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign_mu65 Text.apple apple 65 (some .signMu) "fastpq_mldsa65_sign_mu_apple"
kernel_part 0 1 sign_mu65.tree_eq sign_mu65.judged
dsa_end sign_mu65 Text.apple apple 65 (some .signMu) "fastpq_mldsa65_sign_mu_apple"
end PQ.Dsa.appleRan
