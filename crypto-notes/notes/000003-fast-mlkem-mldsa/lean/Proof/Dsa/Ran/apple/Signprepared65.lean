import Proof.Dsa.Long
import Proof.Dsa.Ran.apple.Apart
namespace PQ.Dsa.appleRan
dsa_find sign_prepared65 Text.apple apple 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_apple"
kernel_part 0 1 sign_prepared65.tree_eq sign_prepared65.judged
dsa_end sign_prepared65 Text.apple apple 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_apple"
end PQ.Dsa.appleRan
