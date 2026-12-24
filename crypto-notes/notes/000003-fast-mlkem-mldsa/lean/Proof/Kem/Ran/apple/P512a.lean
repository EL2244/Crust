import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top keygen512 Text.apple appleBuild p512 0 "fastpq_mlkem512_keygen_apple"
kem_top decaps512 Text.apple appleBuild p512 2 "fastpq_mlkem512_decaps_apple"
kem_top prepare_dk512 Text.apple appleBuild p512 4 "fastpq_mlkem512_prepare_dk_apple"
kem_top encaps_prepared512 Text.apple appleBuild p512 6 "fastpq_mlkem512_encaps_prepared_apple"
end PQ.Kem.appleRan
