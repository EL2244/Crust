import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top encaps1024 Text.zen zenBuild p1024 1 "fastpq_mlkem1024_encaps_zen"
kem_top prepare_ek1024 Text.zen zenBuild p1024 3 "fastpq_mlkem1024_prepare_ek_zen"
kem_top keygen_prepared1024 Text.zen zenBuild p1024 5 "fastpq_mlkem1024_keygen_prepared_zen"
kem_top decaps_prepared1024 Text.zen zenBuild p1024 7 "fastpq_mlkem1024_decaps_prepared_zen"
end PQ.Kem.zenRan
