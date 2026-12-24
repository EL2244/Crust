import Proof.Dsa.Long
import Proof.Dsa.Ran.v2.Apart
namespace PQ.Dsa.v2Ran
dsa_find sign_mu65 Text.v2 v2 65 (some .signMu) "fastpq_mldsa65_sign_mu_v2"
kernel_part 0 1 sign_mu65.tree_eq sign_mu65.judged
dsa_end sign_mu65 Text.v2 v2 65 (some .signMu) "fastpq_mldsa65_sign_mu_v2"
end PQ.Dsa.v2Ran
