import Proof.Port.KemTop
namespace PQ.Kem.Portable
open Spec.Kem
port_top keygen768 p768 0 "fastpq_mlkem768_keygen_portable"
port_top decaps768 p768 2 "fastpq_mlkem768_decaps_portable"
port_top prepare_dk768 p768 4 "fastpq_mlkem768_prepare_dk_portable"
port_top encaps_prepared768 p768 6 "fastpq_mlkem768_encaps_prepared_portable"
end PQ.Kem.Portable
