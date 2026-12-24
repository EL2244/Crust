import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign_prepared65 Text.neon neonB 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_neon"
kernel_part 0 1 sign_prepared65.tree_eq sign_prepared65.judged
dsa_end sign_prepared65 Text.neon neonB 65 (some .signPrepared) "fastpq_mldsa65_sign_prepared_neon"
end PQ.Dsa.neonRan
