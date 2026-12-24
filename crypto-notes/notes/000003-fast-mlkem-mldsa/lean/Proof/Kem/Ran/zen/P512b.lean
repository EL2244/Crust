import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top encaps512 Text.zen zenBuild p512 1 "fastpq_mlkem512_encaps_zen"
kem_top prepare_ek512 Text.zen zenBuild p512 3 "fastpq_mlkem512_prepare_ek_zen"
kem_top keygen_prepared512 Text.zen zenBuild p512 5 "fastpq_mlkem512_keygen_prepared_zen"
kem_top decaps_prepared512 Text.zen zenBuild p512 7 "fastpq_mlkem512_decaps_prepared_zen"
end PQ.Kem.zenRan
