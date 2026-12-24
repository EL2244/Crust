import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top keygen1024 Text.v2 v2Build p1024 0 "fastpq_mlkem1024_keygen_v2"
kem_top decaps1024 Text.v2 v2Build p1024 2 "fastpq_mlkem1024_decaps_v2"
kem_top prepare_dk1024 Text.v2 v2Build p1024 4 "fastpq_mlkem1024_prepare_dk_v2"
kem_top encaps_prepared1024 Text.v2 v2Build p1024 6 "fastpq_mlkem1024_encaps_prepared_v2"
end PQ.Kem.v2Ran
