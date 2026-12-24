import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top keygen768 Text.apple appleBuild p768 0 "fastpq_mlkem768_keygen_apple"
kem_top decaps768 Text.apple appleBuild p768 2 "fastpq_mlkem768_decaps_apple"
kem_top prepare_dk768 Text.apple appleBuild p768 4 "fastpq_mlkem768_prepare_dk_apple"
kem_top encaps_prepared768 Text.apple appleBuild p768 6 "fastpq_mlkem768_encaps_prepared_apple"
end PQ.Kem.appleRan
