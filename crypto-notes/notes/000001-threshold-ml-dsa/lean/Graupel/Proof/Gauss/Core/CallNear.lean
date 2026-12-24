import Common.Hops.Statement.Boxes
import Common.Tools.Prog
import Graupel.Proof.Gauss.Core.Ideal
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Core.Anew
open Classical Function Common
variable {S I Q α β σ : Type}
variable (m : ℕ) (ε : ℝ) (new : Bool)
def low : (x : Redraw.Call Bytes S) → ℕ × Cover → P (Redraw.Call.Reply Out x × ℕ × Cover)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Out)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq : Redraw.game (X := Bytes) (S := S) Out new m ε = Game.on (fun _ : Bytes => unif Out)
    (pure ((), 0, fun _ => none)) (low m ε new) fun b _ => pure b := by
  unfold Redraw.game box; congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp

end Graupel.Proof.Hops.Core.Anew
