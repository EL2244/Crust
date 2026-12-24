import Proof.Bytes.Moves
import Proof.Bytes.dsa_avx2
namespace PQ.Bytes.dsa_avx2
open Isa.Link PQ.Code PQ.Image.dsa_avx2
set_option maxRecDepth 100000
theorem moves : Moves (dsa_avx2, object dsa_avx2) := moves_of (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | 7, _ => piece7
  | _ + 8, k => absurd k (by omega)
end PQ.Bytes.dsa_avx2
