import Proof.Bytes.dsa_wide.P0
import Proof.Bytes.dsa_wide.P1
import Proof.Bytes.dsa_wide.P2
import Proof.Bytes.dsa_wide.P3
import Proof.Bytes.dsa_wide.P4
import Proof.Bytes.dsa_wide.P5
import Proof.Bytes.dsa_wide.P6
namespace PQ.Bytes.dsa_wide
open Isa.Link PQ.Code PQ.Image.dsa_wide
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_wide) : Checked (dsa_wide, object dsa_wide) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | 4, _ => piece4
  | 5, _ => piece5
  | 6, _ => piece6
  | _ + 7, k => absurd k (by omega)
end PQ.Bytes.dsa_wide
