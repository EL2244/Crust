import Proof.Dsa.Long
import Proof.Dsa.Ran.v2.Apart
namespace PQ.Dsa.v2Ran
dsa_find sign_prepared_mu44 Text.v2 v2 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_v2"
kernel_part 0 1 sign_prepared_mu44.tree_eq sign_prepared_mu44.judged
dsa_end sign_prepared_mu44 Text.v2 v2 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_v2"
end PQ.Dsa.v2Ran
