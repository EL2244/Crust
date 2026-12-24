import Proof.Bytes.keccak_apple.P0
import Proof.Bytes.keccak_apple.P1
import Proof.Bytes.keccak_apple.P2
namespace PQ.Bytes.keccak_apple
open Isa.Link PQ.Code PQ.Image.keccak_apple
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_apple) : Checked (keccak_apple, object keccak_apple) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | _ + 3, k => absurd k (by omega)
end PQ.Bytes.keccak_apple
