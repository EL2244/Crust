import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Circuit
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
set_option maxRecDepth 20000
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit.Shape
open Cost.Data (code)
variable {n z ρ σ : ℕ} {t u : Shape} {v w : Val}

theorem bits_iff : (Shape.bits z).Holds (num n) ↔ n.size ≤ z := by
  cases z with
  | zero => exact ⟨fun h => by rw [num.inj h]; exact Nat.le_refl 0, fun h => congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 h))⟩
  | succ z => exact Iff.rfl
theorem value_eq : ∀ {t : Shape}, t.value = some v → t.Holds w → w = v
  | .known _, e, h => h.trans (Option.some.inj e) | .table .., e, h => h.1.trans (Option.some.inj e)
  | .node .., e, _ | .cell .., e, _ => nomatch e
theorem parts_hold {p q : Val} : ∀ {t : Shape}, t.Holds (pair p q) → t.left.Holds p ∧ t.right.Holds q
  | .known _, h => by subst h; exact ⟨rfl, rfl⟩ | .table .., h => by obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | .node .., h | .cell .., h => h

end Cost.Circuit
