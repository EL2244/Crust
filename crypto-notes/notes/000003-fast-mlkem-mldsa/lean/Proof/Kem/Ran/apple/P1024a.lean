import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top keygen1024 Text.apple appleBuild p1024 0 "fastpq_mlkem1024_keygen_apple"
kem_top decaps1024 Text.apple appleBuild p1024 2 "fastpq_mlkem1024_decaps_apple"
kem_top prepare_dk1024 Text.apple appleBuild p1024 4 "fastpq_mlkem1024_prepare_dk_apple"
kem_top encaps_prepared1024 Text.apple appleBuild p1024 6 "fastpq_mlkem1024_encaps_prepared_apple"
end PQ.Kem.appleRan
