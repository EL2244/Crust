import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top encaps1024 Text.neon neonBuild p1024 1 "fastpq_mlkem1024_encaps_neon"
kem_top prepare_ek1024 Text.neon neonBuild p1024 3 "fastpq_mlkem1024_prepare_ek_neon"
kem_top keygen_prepared1024 Text.neon neonBuild p1024 5 "fastpq_mlkem1024_keygen_prepared_neon"
kem_top decaps_prepared1024 Text.neon neonBuild p1024 7 "fastpq_mlkem1024_decaps_prepared_neon"
end PQ.Kem.neonRan
