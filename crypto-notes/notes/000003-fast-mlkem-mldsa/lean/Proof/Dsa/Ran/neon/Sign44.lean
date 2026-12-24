import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign44 Text.neon neonB 44 (some .sign) "fastpq_mldsa44_sign_neon"
kernel_part 0 1 sign44.tree_eq sign44.judged
dsa_end sign44 Text.neon neonB 44 (some .sign) "fastpq_mldsa44_sign_neon"
end PQ.Dsa.neonRan
