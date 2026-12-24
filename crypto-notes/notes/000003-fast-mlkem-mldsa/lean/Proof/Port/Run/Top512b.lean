import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top encaps512 p512 1 "fastpq_mlkem512_encaps_portable"
port_top prepare_ek512 p512 3 "fastpq_mlkem512_prepare_ek_portable"
port_top keygen_prepared512 p512 5 "fastpq_mlkem512_keygen_prepared_portable"
port_top decaps_prepared512 p512 7 "fastpq_mlkem512_decaps_prepared_portable"
end PQ.Kem.Portable
