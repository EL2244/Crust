import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top keygen768 Text.v2 v2Build p768 0 "fastpq_mlkem768_keygen_v2"
kem_top decaps768 Text.v2 v2Build p768 2 "fastpq_mlkem768_decaps_v2"
kem_top prepare_dk768 Text.v2 v2Build p768 4 "fastpq_mlkem768_prepare_dk_v2"
kem_top encaps_prepared768 Text.v2 v2Build p768 6 "fastpq_mlkem768_encaps_prepared_v2"
end PQ.Kem.v2Ran
