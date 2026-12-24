import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top keygen1024 Text.neon neonBuild p1024 0 "fastpq_mlkem1024_keygen_neon"
kem_top decaps1024 Text.neon neonBuild p1024 2 "fastpq_mlkem1024_decaps_neon"
kem_top prepare_dk1024 Text.neon neonBuild p1024 4 "fastpq_mlkem1024_prepare_dk_neon"
kem_top encaps_prepared1024 Text.neon neonBuild p1024 6 "fastpq_mlkem1024_encaps_prepared_neon"
end PQ.Kem.neonRan
