import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top keygen1024 Text.zen zenBuild p1024 0 "fastpq_mlkem1024_keygen_zen"
kem_top decaps1024 Text.zen zenBuild p1024 2 "fastpq_mlkem1024_decaps_zen"
kem_top prepare_dk1024 Text.zen zenBuild p1024 4 "fastpq_mlkem1024_prepare_dk_zen"
kem_top encaps_prepared1024 Text.zen zenBuild p1024 6 "fastpq_mlkem1024_encaps_prepared_zen"
end PQ.Kem.zenRan
