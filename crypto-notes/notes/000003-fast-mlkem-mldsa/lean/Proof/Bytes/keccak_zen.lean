import Proof.Bytes.keccak_zen.P0
import Proof.Bytes.keccak_zen.P1
import Proof.Bytes.keccak_zen.P2
namespace PQ.Bytes.keccak_zen
open Isa.Link PQ.Code PQ.Image.keccak_zen
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_zen) : Checked (keccak_zen, object keccak_zen) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | _ + 3, k => absurd k (by omega)
end PQ.Bytes.keccak_zen
