import Proof.Bytes.edge_avx512.P0
namespace PQ.Bytes.edge_avx512
open Isa.Link PQ.Code PQ.Image.edge_avx512
set_option maxRecDepth 100000
theorem checked (h : Watched edge_avx512) : Checked (edge_avx512, object edge_avx512) := .of h rfl (by decide +kernel) (by decide +kernel) worst fun
  | 0, _ => piece0
  | _ + 1, k => absurd k (by omega)
end PQ.Bytes.edge_avx512
