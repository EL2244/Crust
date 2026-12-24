import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top keygen512 Text.v2 v2Build p512 0 "fastpq_mlkem512_keygen_v2"
kem_top decaps512 Text.v2 v2Build p512 2 "fastpq_mlkem512_decaps_v2"
kem_top prepare_dk512 Text.v2 v2Build p512 4 "fastpq_mlkem512_prepare_dk_v2"
kem_top encaps_prepared512 Text.v2 v2Build p512 6 "fastpq_mlkem512_encaps_prepared_v2"
end PQ.Kem.v2Ran
