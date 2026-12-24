import Graupel.Adaptive.Keys.Proof.JoinTop
import Graupel.Moves.Proof.MemoryGood
import Graupel.Moves.Proof.NatRuns
import Graupel.Moves.Proof.WidePlan
/-! # Across resharing, the join: the machine at which a step reads its coins -/
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (point point_inj fixed_leaves forgesV_mono onSupport run_via run_test run_behind)
variable {E : Evaluator} {L : Line} {m : Memory E L}
theorem at'_seat {j B a u} (e : m.at' j B a = some u) : (u.1.B.t.c, u.1.j) = (B.t.c, j) := by rw [(at'_data e).1, (at'_data e).2.1]
theorem Chain.seat (c : Chain m) {j B a y} (e : m.live j B a = some y) : (y.B.t.c, y.j) = (B.t.c, j) := by rw [(c.live e).1, (c.live e).2.1]
end Graupel.Reshare.Moves.Wide
