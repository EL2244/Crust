import Proof.Bytes.keccak_v2.P0
import Proof.Bytes.keccak_v2.P1
import Proof.Bytes.keccak_v2.P2
namespace PQ.Bytes.keccak_v2
open Isa.Link PQ.Code PQ.Image.keccak_v2
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_v2) : Checked (keccak_v2, object keccak_v2) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | _ + 3, k => absurd k (by omega)
end PQ.Bytes.keccak_v2
