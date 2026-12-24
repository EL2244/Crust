import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top keygen1024 p1024 0 "fastpq_mlkem1024_keygen_portable"
port_top decaps1024 p1024 2 "fastpq_mlkem1024_decaps_portable"
port_top prepare_dk1024 p1024 4 "fastpq_mlkem1024_prepare_dk_portable"
port_top encaps_prepared1024 p1024 6 "fastpq_mlkem1024_encaps_prepared_portable"
end PQ.Kem.Portable
