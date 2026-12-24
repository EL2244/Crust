import Proof.Bytes.Moves
import Proof.Bytes.edge_avx512
namespace PQ.Bytes.edge_avx512
open Isa.Link PQ.Code PQ.Image.edge_avx512
set_option maxRecDepth 100000
theorem moves : Moves (edge_avx512, object edge_avx512) := moves_of (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | _ + 1, k => absurd k (by omega)
end PQ.Bytes.edge_avx512
