import Proof.Bytes.Moves
import Proof.Bytes.keccak_avx512
namespace PQ.Bytes.keccak_avx512
open Isa.Link PQ.Code PQ.Image.keccak_avx512
set_option maxRecDepth 100000
theorem moves : Moves (keccak_avx512, object keccak_avx512) := moves_of (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | _ + 4, k => absurd k (by omega)
end PQ.Bytes.keccak_avx512
