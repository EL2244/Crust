import Proof.Kem.Final
import Proof.Text.neon
namespace PQ.Kem.neonRan
open Spec.Kem
kem_top keygen512 Text.neon neonBuild p512 0 "fastpq_mlkem512_keygen_neon"
kem_top decaps512 Text.neon neonBuild p512 2 "fastpq_mlkem512_decaps_neon"
kem_top prepare_dk512 Text.neon neonBuild p512 4 "fastpq_mlkem512_prepare_dk_neon"
kem_top encaps_prepared512 Text.neon neonBuild p512 6 "fastpq_mlkem512_encaps_prepared_neon"
end PQ.Kem.neonRan
