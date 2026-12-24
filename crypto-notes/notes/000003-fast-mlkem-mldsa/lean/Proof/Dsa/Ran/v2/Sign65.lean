import Proof.Dsa.Long
import Proof.Dsa.Ran.v2.Apart
namespace PQ.Dsa.v2Ran
dsa_find sign65 Text.v2 v2 65 (some .sign) "fastpq_mldsa65_sign_v2"
kernel_part 0 1 sign65.tree_eq sign65.judged
dsa_end sign65 Text.v2 v2 65 (some .sign) "fastpq_mldsa65_sign_v2"
end PQ.Dsa.v2Ran
