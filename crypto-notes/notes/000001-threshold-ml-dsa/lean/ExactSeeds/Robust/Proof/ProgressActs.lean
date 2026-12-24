import ExactSeeds.Robust.Proof.ProgressActsStart
/-! Progress: what honest members do with starts, replies, lists, closes and audits. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
section Onward
variable {root list} (A : J.At m u o h w) (g : J.Gives (m.note u o) u e y) (r : Replies u o h h' root list)
  (run : Runs (toAll Y.H Y.E u.O fun j => .reply j u.au (((m.note u o).tasks u.au j).length - 1) e root list) w o' w')
include A g r run
theorem onward_at (n : (Y.X.next u e y).step Y.X.t ≠ .stop) : J.At (m.note u o) (Y.X.next u e y) o' h' w' ∧ Apart univ w w' :=
  onward_at' A g r run n
theorem onward_shut (a : u.au = false) (n : (Y.X.next u e y).step Y.X.t = .stop) :
    J.Shut (m.note u o) (Y.X.next u e y) w' ∧ Apart univ w w' := onward_shut' A g r run a n
theorem onward_passed (a : u.au = true) (n : u.Reveals Y.X.t) : Rest (m.note u o) w' ∧ (J.b, 0) ∈ w'.L.passed ∧ Apart univ w w' :=
  onward_passed' A g r run a n
end Onward
/-- A list that does not sum to zero makes the honest members close. -/
theorem list_fails (A : J.At m u o h w) (r : u.Reveals Y.X.t) {E} (op : Opens u o h E) (z : ¬ Zero u h E)
    (run : Runs (toAll Y.H Y.E u.O fun j => .reply j u.au (((m.note u o).tasks u.au j).length - 1) 0 none (some E)) w o' w') :
    J.Paused (m.note u o) u w' ∧ Apart univ w w' := list_fails' A r op z run
theorem start_at (R : J.Ready m w) {g} (run : Runs (toAll Y.H Y.E J.r.O (.start · J.r [J.lay])) w o w')
    (e : Y.T (.name (m.naming J.r [J.lay])) = some g) :
    J.At (openAll false J.r.O m) (m.first J.r [J.lay] g) o (none, fun _ => none) w' ∧ Apart univ w w' ∧ J.r ∈ w'.L.started :=
  start_at' R run e
theorem close_all {O : Finset Y.G.H} {n : Y.G.H → ℕ} (run : Runs (toAll Y.H Y.E O fun j => .plain (.closeRun j (n j))) w o w') (R : Rest m w) :
    Rest m w' ∧ Apart univ w w' ∧ ∀ J : Turn Y, J.Shut m v w → J.Shut m v w' := close_all' run R
theorem audit_at (S : J.Shut m v w) {g} (run : Runs (toAll Y.H Y.E J.r.O (.audit · [(J.b, 0)])) w o w')
    (e : Y.T (.audit [((v.seen 0).tag, v.g)]) = some g) :
    J.At (openAll true J.r.O m) (auditing Y.X.t (J.shut v) [] g) o (none, fun _ => none) w' ∧ Apart univ w w' :=
  audit_at' S run e
end ExactSeeds.Robust.Proof.Progress
