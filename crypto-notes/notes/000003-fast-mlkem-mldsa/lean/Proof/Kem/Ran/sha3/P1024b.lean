import Proof.Kem.Final
import Proof.Text.sha3
namespace PQ.Kem.sha3Ran
open Spec.Kem
kem_top encaps1024 Text.sha3 sha3Build p1024 1 "fastpq_mlkem1024_encaps_sha3"
kem_top prepare_ek1024 Text.sha3 sha3Build p1024 3 "fastpq_mlkem1024_prepare_ek_sha3"
kem_top keygen_prepared1024 Text.sha3 sha3Build p1024 5 "fastpq_mlkem1024_keygen_prepared_sha3"
kem_top decaps_prepared1024 Text.sha3 sha3Build p1024 7 "fastpq_mlkem1024_decaps_prepared_sha3"
end PQ.Kem.sha3Ran
