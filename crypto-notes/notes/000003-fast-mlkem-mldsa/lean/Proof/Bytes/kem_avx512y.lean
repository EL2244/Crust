import Proof.Bytes.kem_avx512y.P0
import Proof.Bytes.kem_avx512y.P1
import Proof.Bytes.kem_avx512y.P2
import Proof.Bytes.kem_avx512y.P3
import Proof.Bytes.kem_avx512y.P4
import Proof.Bytes.kem_avx512y.P5
import Proof.Bytes.kem_avx512y.P6
namespace PQ.Bytes.kem_avx512y
open Isa.Link PQ.Code PQ.Image.kem_avx512y
set_option maxRecDepth 100000
theorem checked (h : Watched kem_avx512y) : Checked (kem_avx512y, object kem_avx512y) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | _ + 7, k => absurd k (by omega)
end PQ.Bytes.kem_avx512y
