import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top keygen512 Text.sha3 sha3Build p512 0 "fastpq_mlkem512_keygen_sha3"
kem_top decaps512 Text.sha3 sha3Build p512 2 "fastpq_mlkem512_decaps_sha3"
kem_top prepare_dk512 Text.sha3 sha3Build p512 4 "fastpq_mlkem512_prepare_dk_sha3"
kem_top encaps_prepared512 Text.sha3 sha3Build p512 6 "fastpq_mlkem512_encaps_prepared_sha3"
end PQ.Kem.sha3Ran
