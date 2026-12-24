import Proof.Bytes.keccak_avx512.P0
import Proof.Bytes.keccak_avx512.P1
import Proof.Bytes.keccak_avx512.P2
import Proof.Bytes.keccak_avx512.P3
namespace PQ.Bytes.keccak_avx512
open Isa.Link PQ.Code PQ.Image.keccak_avx512
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_avx512) : Checked (keccak_avx512, object keccak_avx512) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | _ + 4, k => absurd k (by omega)
end PQ.Bytes.keccak_avx512
