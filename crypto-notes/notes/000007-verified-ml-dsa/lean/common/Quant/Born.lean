import Quant.Tools
/-! The Born run of a quantum program on a fixed table keeps its query budget. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist
open Cover (Rets)
variable {X Y Q A α β τ σ : Type} [DecidableEq X] {R : Reg X Y}

theorem born_budget {c : Q → Nat} {cq n : Nat} (h : X → Y) {T : QP R Q A α} (hT : T.Budget c cq n) (v : R.V) :
    Prog.Budget c (T.born h v) n := by
  induction T generalizing n v with
  | ret x => trivial
  | ask q k ih => exact ⟨hT.1, fun a => ih a (hT.2 a) v⟩
  | coin d k ih => exact fun b hb => ih b (hT b hb) v
  | meas I k ih => exact fun o _ => ih o (hT o) _
  | qry u k ih => exact (ih hT.2 _).mono (Nat.sub_le _ _)

end MlDsa.Quant
