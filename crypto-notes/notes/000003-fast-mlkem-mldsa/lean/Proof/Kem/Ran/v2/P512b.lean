import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top encaps512 Text.v2 v2Build p512 1 "fastpq_mlkem512_encaps_v2"
kem_top prepare_ek512 Text.v2 v2Build p512 3 "fastpq_mlkem512_prepare_ek_v2"
kem_top keygen_prepared512 Text.v2 v2Build p512 5 "fastpq_mlkem512_keygen_prepared_v2"
kem_top decaps_prepared512 Text.v2 v2Build p512 7 "fastpq_mlkem512_decaps_prepared_v2"
end PQ.Kem.v2Ran
