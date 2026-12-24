import Proof.Bytes.dsa_avx512y.P0
import Proof.Bytes.dsa_avx512y.P1
import Proof.Bytes.dsa_avx512y.P2
import Proof.Bytes.dsa_avx512y.P3
import Proof.Bytes.dsa_avx512y.P4
import Proof.Bytes.dsa_avx512y.P5
import Proof.Bytes.dsa_avx512y.P6
import Proof.Bytes.dsa_avx512y.P7
import Proof.Bytes.dsa_avx512y.P8
namespace PQ.Bytes.dsa_avx512y
open Isa.Link PQ.Code PQ.Image.dsa_avx512y
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_avx512y) : Checked (dsa_avx512y, object dsa_avx512y) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | 7, _ => piece7
  | 8, _ => piece8
  | _ + 9, k => absurd k (by omega)
end PQ.Bytes.dsa_avx512y
