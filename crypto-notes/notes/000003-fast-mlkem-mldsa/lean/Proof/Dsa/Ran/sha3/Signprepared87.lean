import Proof.Dsa.Long
import Proof.Dsa.Ran.sha3.Apart
namespace PQ.Dsa.sha3Ran
dsa_find sign_prepared87 Text.sha3 sha3 87 (some .signPrepared) "fastpq_mldsa87_sign_prepared_sha3"
kernel_part 0 1 sign_prepared87.tree_eq sign_prepared87.judged
dsa_end sign_prepared87 Text.sha3 sha3 87 (some .signPrepared) "fastpq_mldsa87_sign_prepared_sha3"
end PQ.Dsa.sha3Ran
