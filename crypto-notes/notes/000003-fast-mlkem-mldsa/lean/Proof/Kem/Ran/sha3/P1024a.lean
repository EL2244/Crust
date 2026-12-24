import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top keygen1024 Text.sha3 sha3Build p1024 0 "fastpq_mlkem1024_keygen_sha3"
kem_top decaps1024 Text.sha3 sha3Build p1024 2 "fastpq_mlkem1024_decaps_sha3"
kem_top prepare_dk1024 Text.sha3 sha3Build p1024 4 "fastpq_mlkem1024_prepare_dk_sha3"
kem_top encaps_prepared1024 Text.sha3 sha3Build p1024 6 "fastpq_mlkem1024_encaps_prepared_sha3"
end PQ.Kem.sha3Ran
