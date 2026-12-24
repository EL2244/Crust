import Proof.Kem.Final
import Proof.Text.apple
namespace PQ.Kem.appleRan
open Spec.Kem
kem_top encaps768 Text.apple appleBuild p768 1 "fastpq_mlkem768_encaps_apple"
kem_top prepare_ek768 Text.apple appleBuild p768 3 "fastpq_mlkem768_prepare_ek_apple"
kem_top keygen_prepared768 Text.apple appleBuild p768 5 "fastpq_mlkem768_keygen_prepared_apple"
kem_top decaps_prepared768 Text.apple appleBuild p768 7 "fastpq_mlkem768_decaps_prepared_apple"
end PQ.Kem.appleRan
