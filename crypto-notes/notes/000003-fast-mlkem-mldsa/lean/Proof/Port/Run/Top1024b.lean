import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top encaps1024 p1024 1 "fastpq_mlkem1024_encaps_portable"
port_top prepare_ek1024 p1024 3 "fastpq_mlkem1024_prepare_ek_portable"
port_top keygen_prepared1024 p1024 5 "fastpq_mlkem1024_keygen_prepared_portable"
port_top decaps_prepared1024 p1024 7 "fastpq_mlkem1024_decaps_prepared_portable"
end PQ.Kem.Portable
