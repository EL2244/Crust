import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_prepared44 Text.neon neonB 44 (some .signPrepared) "fastpq_mldsa44_sign_prepared_neon"
kernel_part 0 1 sign_prepared44.tree_eq sign_prepared44.judged
dsa_end sign_prepared44 Text.neon neonB 44 (some .signPrepared) "fastpq_mldsa44_sign_prepared_neon"
end PQ.Dsa.neonRan
