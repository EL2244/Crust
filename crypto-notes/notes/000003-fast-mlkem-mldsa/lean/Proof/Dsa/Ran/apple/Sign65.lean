import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign65 Text.apple apple 65 (some .sign) "fastpq_mldsa65_sign_apple"
kernel_part 0 1 sign65.tree_eq sign65.judged
dsa_end sign65 Text.apple apple 65 (some .sign) "fastpq_mldsa65_sign_apple"
end PQ.Dsa.appleRan
