import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign65 Text.neon neonB 65 (some .sign) "fastpq_mldsa65_sign_neon"
kernel_part 0 1 sign65.tree_eq sign65.judged
dsa_end sign65 Text.neon neonB 65 (some .sign) "fastpq_mldsa65_sign_neon"
end PQ.Dsa.neonRan
