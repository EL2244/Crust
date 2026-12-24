import Proof.Bytes.dsa_avx2.P0
import Proof.Bytes.dsa_avx2.P1
import Proof.Bytes.dsa_avx2.P2
import Proof.Bytes.dsa_avx2.P3
import Proof.Bytes.dsa_avx2.P4
import Proof.Bytes.dsa_avx2.P5
import Proof.Bytes.dsa_avx2.P6
import Proof.Bytes.dsa_avx2.P7
namespace PQ.Bytes.dsa_avx2
open Isa.Link PQ.Code PQ.Image.dsa_avx2
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_avx2) : Checked (dsa_avx2, object dsa_avx2) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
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
