import Proof.Dsa.Long
import Proof.Dsa.Ran.neon.Apart
namespace PQ.Dsa.neonRan
dsa_find sign87 Text.neon neonB 87 (some .sign) "fastpq_mldsa87_sign_neon"
kernel_part 0 1 sign87.tree_eq sign87.judged
dsa_end sign87 Text.neon neonB 87 (some .sign) "fastpq_mldsa87_sign_neon"
end PQ.Dsa.neonRan
