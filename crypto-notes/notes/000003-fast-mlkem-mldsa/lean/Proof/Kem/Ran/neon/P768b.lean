import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top encaps768 Text.neon neonBuild p768 1 "fastpq_mlkem768_encaps_neon"
kem_top prepare_ek768 Text.neon neonBuild p768 3 "fastpq_mlkem768_prepare_ek_neon"
kem_top keygen_prepared768 Text.neon neonBuild p768 5 "fastpq_mlkem768_keygen_prepared_neon"
kem_top decaps_prepared768 Text.neon neonBuild p768 7 "fastpq_mlkem768_decaps_prepared_neon"
end PQ.Kem.neonRan
