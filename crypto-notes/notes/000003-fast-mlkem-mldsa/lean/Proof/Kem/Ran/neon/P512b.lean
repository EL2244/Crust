import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top encaps512 Text.neon neonBuild p512 1 "fastpq_mlkem512_encaps_neon"
kem_top prepare_ek512 Text.neon neonBuild p512 3 "fastpq_mlkem512_prepare_ek_neon"
kem_top keygen_prepared512 Text.neon neonBuild p512 5 "fastpq_mlkem512_keygen_prepared_neon"
kem_top decaps_prepared512 Text.neon neonBuild p512 7 "fastpq_mlkem512_decaps_prepared_neon"
end PQ.Kem.neonRan
