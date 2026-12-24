import Proof.Dsa.Long
import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_find sign_prepared65 Text.sha3 sha3 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_sha3"
kernel_part 0 1 sign_prepared65.tree_eq sign_prepared65.judged
dsa_end sign_prepared65 Text.sha3 sha3 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_sha3"
end PQ.Dsa.sha3Ran
