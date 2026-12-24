import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.EachServe
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q Q₂ Q₃ α β : Type} {R : Q → Type}

theorem _root_.Common.Leaves.mono {P P' : β → Prop} : ∀ {p : Prog Q R β}, Leaves P p → (∀ b, P b → P' b) → Leaves P' p
  | .ret _, h, H => H _ h
  | .draw _ _, h, H => fun b => (h b).mono H
  | .ask _ _, h, H => fun b => (h b).mono H
theorem leaves_all {P : β → Prop} (H : ∀ b, P b) : ∀ p : Prog Q R β, Leaves P p
  | .ret _ => H _
  | .draw _ k => fun b => leaves_all H (k b)
  | .ask _ k => fun b => leaves_all H (k b)
theorem choose_code [Data α] [i : Inj α] (x : α) (h : ∃ a : α, code a = code x) : h.choose = x := i.out h.choose_spec
variable [Data Q] [∀ x, Data (R x)]
theorem boxed_code [Data α] [Inj α] [Data β] (f : α → Prog Q R β) (x : α) : boxed f (code x) = coded (f x) := by
  have h : Codes α (code x) := ⟨x, rfl⟩
  rw [boxed, dif_pos h, choose_code x h]
variable [∀ x, Inj (R x)] [Data β]
variable [Data α] [Inj α] {j s n m q k a₀ a : ℕ} {c d : Code}
abbrev boxBy (j : ℕ) (c d : Code) : Code := .comp (.comp .fst (.serve (.box j) (viaHost d))) (.pair c .id)

end Cost
