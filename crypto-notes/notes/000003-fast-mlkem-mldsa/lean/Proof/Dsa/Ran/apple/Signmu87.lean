import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign_mu87 Text.apple apple 87 (some .signMu) "fastpq_mldsa87_sign_mu_apple"
kernel_part 0 1 sign_mu87.tree_eq sign_mu87.judged
dsa_end sign_mu87 Text.apple apple 87 (some .signMu) "fastpq_mldsa87_sign_mu_apple"
end PQ.Dsa.appleRan
