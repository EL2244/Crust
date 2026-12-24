import Proof.Bytes.Moves
import Proof.Bytes.keccak_avx512y
namespace PQ.Bytes.keccak_avx512y
open Isa.Link PQ.Code PQ.Image.keccak_avx512y
set_option maxRecDepth 100000
theorem moves : Moves (keccak_avx512y, object keccak_avx512y) := moves_of (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | _ + 2, k => absurd k (by omega)
end PQ.Bytes.keccak_avx512y
