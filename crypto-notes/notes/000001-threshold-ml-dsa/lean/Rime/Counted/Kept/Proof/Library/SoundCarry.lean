import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept.Library.Sound
open Classical Shared.Games Shared.GamesRime Common
variable {a g e j m k y : ℕ}

theorem events_paid {κ : ℕ} (paid : List (ℕ × ℕ)) (h : ∀ e ∈ paid, e.2 ≤ κ * e.1) : (paid.map (·.2)).sum ≤ κ * (paid.map (·.1)).sum := by
  induction paid with
  | nil => simp
  | cons e l ih =>
    have := h e (by simp); have := ih fun e q => h e (by simp [q])
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
end Rime.Counted.Kept.Library.Sound
