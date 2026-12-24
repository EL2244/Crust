import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top encaps512 Text.sha3 sha3Build p512 1 "fastpq_mlkem512_encaps_sha3"
kem_top prepare_ek512 Text.sha3 sha3Build p512 3 "fastpq_mlkem512_prepare_ek_sha3"
kem_top keygen_prepared512 Text.sha3 sha3Build p512 5 "fastpq_mlkem512_keygen_prepared_sha3"
kem_top decaps_prepared512 Text.sha3 sha3Build p512 7 "fastpq_mlkem512_decaps_prepared_sha3"
end PQ.Kem.sha3Ran
