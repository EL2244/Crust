import Proof.Dsa.Long
import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_find sign44 Text.sha3 sha3 44 (some .sign) "fastpq_mldsa44_sign_sha3"
kernel_part 0 1 sign44.tree_eq sign44.judged
dsa_end sign44 Text.sha3 sha3 44 (some .sign) "fastpq_mldsa44_sign_sha3"
end PQ.Dsa.sha3Ran
