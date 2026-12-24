import Proof.Bytes.dsa_neon.P0
import Proof.Bytes.dsa_neon.P1
import Proof.Bytes.dsa_neon.P2
import Proof.Bytes.dsa_neon.P3
import Proof.Bytes.dsa_neon.P4
import Proof.Bytes.dsa_neon.P5
import Proof.Bytes.dsa_neon.P6
import Proof.Bytes.dsa_neon.P7
import Proof.Bytes.dsa_neon.P8
import Proof.Bytes.dsa_neon.P9
import Proof.Bytes.dsa_neon.P10
import Proof.Bytes.dsa_neon.P11
import Proof.Bytes.dsa_neon.P12
import Proof.Bytes.dsa_neon.P13
import Proof.Bytes.dsa_neon.P14
import Proof.Bytes.dsa_neon.P15
namespace PQ.Bytes.dsa_neon
open Isa.Link PQ.Code PQ.Image.dsa_neon
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_neon) : Checked (dsa_neon, object dsa_neon) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | 7, _ => piece7
  | 8, _ => piece8
  | 9, _ => piece9
  | 10, _ => piece10
  | 11, _ => piece11
  | 12, _ => piece12
  | 13, _ => piece13
  | 14, _ => piece14
  | 15, _ => piece15
  | _ + 16, k => absurd k (by omega)
end PQ.Bytes.dsa_neon
