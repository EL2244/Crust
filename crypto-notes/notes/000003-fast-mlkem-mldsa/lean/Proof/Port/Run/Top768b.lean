import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top encaps768 p768 1 "fastpq_mlkem768_encaps_portable"
port_top prepare_ek768 p768 3 "fastpq_mlkem768_prepare_ek_portable"
port_top keygen_prepared768 p768 5 "fastpq_mlkem768_keygen_prepared_portable"
port_top decaps_prepared768 p768 7 "fastpq_mlkem768_decaps_prepared_portable"
end PQ.Kem.Portable
