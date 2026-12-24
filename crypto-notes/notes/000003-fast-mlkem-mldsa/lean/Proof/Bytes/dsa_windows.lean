import Proof.Bytes.dsa_windows.P0
import Proof.Bytes.dsa_windows.P1
import Proof.Bytes.dsa_windows.P2
import Proof.Bytes.dsa_windows.P3
namespace PQ.Bytes.dsa_windows
open Isa.Link PQ.Code PQ.Image.dsa_windows
set_option maxRecDepth 100000
theorem checked (h : Watched dsa_windows) : Checked (dsa_windows, object dsa_windows) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | 1, _ => piece1
  | 2, _ => piece2
  | 3, _ => piece3
  | _ + 4, k => absurd k (by omega)
end PQ.Bytes.dsa_windows
