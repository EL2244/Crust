import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top keygen512 p512 0 "fastpq_mlkem512_keygen_portable"
port_top decaps512 p512 2 "fastpq_mlkem512_decaps_portable"
port_top prepare_dk512 p512 4 "fastpq_mlkem512_prepare_dk_portable"
port_top encaps_prepared512 p512 6 "fastpq_mlkem512_encaps_prepared_portable"
end PQ.Kem.Portable
