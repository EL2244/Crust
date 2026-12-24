import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top encaps1024 Text.apple appleBuild p1024 1 "fastpq_mlkem1024_encaps_apple"
kem_top prepare_ek1024 Text.apple appleBuild p1024 3 "fastpq_mlkem1024_prepare_ek_apple"
kem_top keygen_prepared1024 Text.apple appleBuild p1024 5 "fastpq_mlkem1024_keygen_prepared_apple"
kem_top decaps_prepared1024 Text.apple appleBuild p1024 7 "fastpq_mlkem1024_decaps_prepared_apple"
end PQ.Kem.appleRan
