import Proof.Bytes.keccak_avx512y.P0
import Proof.Bytes.keccak_avx512y.P1
namespace PQ.Bytes.keccak_avx512y
open Isa.Link PQ.Code PQ.Image.keccak_avx512y
set_option maxRecDepth 100000
theorem checked (h : Watched keccak_avx512y) : Checked (keccak_avx512y, object keccak_avx512y) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | _ + 2, k => absurd k (by omega)
end PQ.Bytes.keccak_avx512y
