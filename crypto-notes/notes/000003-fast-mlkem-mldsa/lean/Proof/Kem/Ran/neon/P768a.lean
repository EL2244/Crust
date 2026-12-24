import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top keygen768 Text.neon neonBuild p768 0 "fastpq_mlkem768_keygen_neon"
kem_top decaps768 Text.neon neonBuild p768 2 "fastpq_mlkem768_decaps_neon"
kem_top prepare_dk768 Text.neon neonBuild p768 4 "fastpq_mlkem768_prepare_dk_neon"
kem_top encaps_prepared768 Text.neon neonBuild p768 6 "fastpq_mlkem768_encaps_prepared_neon"
end PQ.Kem.neonRan
