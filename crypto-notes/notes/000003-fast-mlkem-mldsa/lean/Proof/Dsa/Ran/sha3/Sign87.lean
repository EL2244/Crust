import Proof.Dsa.Long
import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_find sign87 Text.sha3 sha3 87 (some .sign) "fastpq_mldsa87_sign_sha3"
kernel_part 0 1 sign87.tree_eq sign87.judged
dsa_end sign87 Text.sha3 sha3 87 (some .sign) "fastpq_mldsa87_sign_sha3"
end PQ.Dsa.sha3Ran
