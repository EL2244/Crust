import Proof.Dsa.Long
import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_find sign_prepared_mu44 Text.sha3 sha3 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_sha3"
kernel_part 0 1 sign_prepared_mu44.tree_eq sign_prepared_mu44.judged
dsa_end sign_prepared_mu44 Text.sha3 sha3 44 (some .signPreparedMu) "fastpq_mldsa44_sign_prepared_mu_sha3"
end PQ.Dsa.sha3Ran
