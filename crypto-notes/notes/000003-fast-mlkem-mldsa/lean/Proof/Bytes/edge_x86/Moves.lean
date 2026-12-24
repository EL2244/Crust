import Proof.Bytes.Moves
import Proof.Bytes.edge_x86
namespace PQ.Bytes.edge_x86
open Isa.Link PQ.Code PQ.Image.edge_x86
set_option maxRecDepth 100000
theorem moves : Moves (edge_x86, object edge_x86) := moves_of (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | _ + 1, k => absurd k (by omega)
end PQ.Bytes.edge_x86
