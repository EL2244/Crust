import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top encaps768 Text.v2 v2Build p768 1 "fastpq_mlkem768_encaps_v2"
kem_top prepare_ek768 Text.v2 v2Build p768 3 "fastpq_mlkem768_prepare_ek_v2"
kem_top keygen_prepared768 Text.v2 v2Build p768 5 "fastpq_mlkem768_keygen_prepared_v2"
kem_top decaps_prepared768 Text.v2 v2Build p768 7 "fastpq_mlkem768_decaps_prepared_v2"
end PQ.Kem.v2Ran
