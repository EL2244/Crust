import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top encaps768 Text.zen zenBuild p768 1 "fastpq_mlkem768_encaps_zen"
kem_top prepare_ek768 Text.zen zenBuild p768 3 "fastpq_mlkem768_prepare_ek_zen"
kem_top keygen_prepared768 Text.zen zenBuild p768 5 "fastpq_mlkem768_keygen_prepared_zen"
kem_top decaps_prepared768 Text.zen zenBuild p768 7 "fastpq_mlkem768_decaps_prepared_zen"
end PQ.Kem.zenRan
