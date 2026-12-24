import Proof.Bytes.keccak_neon.P0
import Proof.Bytes.keccak_neon.P1
import Proof.Bytes.keccak_neon.P2
import Proof.Bytes.keccak_neon.P3
namespace PQ.Bytes.keccak_neon
open Isa.Link PQ.Code PQ.Image.keccak_neon
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_neon) : Checked (keccak_neon, object keccak_neon) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | _ + 4, k => absurd k (by omega)
end PQ.Bytes.keccak_neon
