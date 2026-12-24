import Proof.Bytes.dsa_sample_neon.P0
import Proof.Bytes.dsa_sample_neon.P1
namespace PQ.Bytes.dsa_sample_neon
open Isa.Link PQ.Code PQ.Image.dsa_sample_neon
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_sample_neon) : Checked (dsa_sample_neon, object dsa_sample_neon) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | _ + 2, k => absurd k (by omega)
end PQ.Bytes.dsa_sample_neon
