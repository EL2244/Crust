import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top encaps512 Text.apple appleBuild p512 1 "fastpq_mlkem512_encaps_apple"
kem_top prepare_ek512 Text.apple appleBuild p512 3 "fastpq_mlkem512_prepare_ek_apple"
kem_top keygen_prepared512 Text.apple appleBuild p512 5 "fastpq_mlkem512_keygen_prepared_apple"
kem_top decaps_prepared512 Text.apple appleBuild p512 7 "fastpq_mlkem512_decaps_prepared_apple"
end PQ.Kem.appleRan
