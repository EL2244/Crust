import Proof.Kem.Final
import Proof.Text.v2
namespace PQ.Kem.v2Ran
open Spec.Kem
kem_top encaps1024 Text.v2 v2Build p1024 1 "fastpq_mlkem1024_encaps_v2"
kem_top prepare_ek1024 Text.v2 v2Build p1024 3 "fastpq_mlkem1024_prepare_ek_v2"
kem_top keygen_prepared1024 Text.v2 v2Build p1024 5 "fastpq_mlkem1024_keygen_prepared_v2"
kem_top decaps_prepared1024 Text.v2 v2Build p1024 7 "fastpq_mlkem1024_decaps_prepared_v2"
end PQ.Kem.v2Ran
