import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top encaps768 Text.sha3 sha3Build p768 1 "fastpq_mlkem768_encaps_sha3"
kem_top prepare_ek768 Text.sha3 sha3Build p768 3 "fastpq_mlkem768_prepare_ek_sha3"
kem_top keygen_prepared768 Text.sha3 sha3Build p768 5 "fastpq_mlkem768_keygen_prepared_sha3"
kem_top decaps_prepared768 Text.sha3 sha3Build p768 7 "fastpq_mlkem768_decaps_prepared_sha3"
end PQ.Kem.sha3Ran
