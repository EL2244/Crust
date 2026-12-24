import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top keygen768 Text.sha3 sha3Build p768 0 "fastpq_mlkem768_keygen_sha3"
kem_top decaps768 Text.sha3 sha3Build p768 2 "fastpq_mlkem768_decaps_sha3"
kem_top prepare_dk768 Text.sha3 sha3Build p768 4 "fastpq_mlkem768_prepare_dk_sha3"
kem_top encaps_prepared768 Text.sha3 sha3Build p768 6 "fastpq_mlkem768_encaps_prepared_sha3"
end PQ.Kem.sha3Ran
