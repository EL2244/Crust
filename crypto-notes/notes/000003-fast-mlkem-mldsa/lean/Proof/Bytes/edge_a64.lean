import Proof.Bytes.edge_a64.P0
namespace PQ.Bytes.edge_a64
open Isa.Link PQ.Code PQ.Image.edge_a64
set_option maxRecDepth 100000
theorem checked (h : Watched edge_a64) : Checked (edge_a64, object edge_a64) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | _ + 1, k => absurd k (by omega)
end PQ.Bytes.edge_a64
