import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top keygen512 Text.zen zenBuild p512 0 "fastpq_mlkem512_keygen_zen"
kem_top decaps512 Text.zen zenBuild p512 2 "fastpq_mlkem512_decaps_zen"
kem_top prepare_dk512 Text.zen zenBuild p512 4 "fastpq_mlkem512_prepare_dk_zen"
kem_top encaps_prepared512 Text.zen zenBuild p512 6 "fastpq_mlkem512_encaps_prepared_zen"
end PQ.Kem.zenRan
