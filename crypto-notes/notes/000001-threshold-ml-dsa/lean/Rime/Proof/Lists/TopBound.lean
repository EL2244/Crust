import Common.Hops.Proof.SolverShape
import Rime.Model.FewerAttempts
import Rime.Proof.Bound.Statement.Rows
import Rime.Proof.Lists.Shape
noncomputable section
namespace Rime.Lists
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
theorem leads_late {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    Hop.ShapedAbove (toTriesLate C') Dealt.Call.isOra Tries.Call.isOra (fun s => (s.1.1.kept.cells, s.2.prints))
      (fun d => Bound.Cells ((ℓ.K + 5) * W.qC) d.1 ∧ d.2.length ≤ W.qC) (max · 2) (3 * Sess.work ℓ) (2 ^ ℓ.n) j adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := shape ℓ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨codes j hj ℓ W, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
end Rime.Lists
