import Proof.Kem.Final
import Proof.Text.zen
namespace PQ.Kem.zenRan
open Spec.Kem
kem_top keygen768 Text.zen zenBuild p768 0 "fastpq_mlkem768_keygen_zen"
kem_top decaps768 Text.zen zenBuild p768 2 "fastpq_mlkem768_decaps_zen"
kem_top prepare_dk768 Text.zen zenBuild p768 4 "fastpq_mlkem768_prepare_dk_zen"
kem_top encaps_prepared768 Text.zen zenBuild p768 6 "fastpq_mlkem768_encaps_prepared_zen"
end PQ.Kem.zenRan
