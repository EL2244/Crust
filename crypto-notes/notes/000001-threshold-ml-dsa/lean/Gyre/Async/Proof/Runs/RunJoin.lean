import Mathlib
import Gyre.Async.Statement.Acts.Base

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def Clean (m : List (Fact ℕ A)) : Prop := ∀ y ∈ m, (∃ t, y = .ok t) ∨ ∃ o, y = .holds o

theorem aboveMark_clean {x : Proc ℕ A} (h : Clean x.mem) (s : Sid ℕ A) : c.aboveMark x s = true := by
  unfold Ctx.aboveMark
  rw [List.all_eq_true]
  intro y hy
  rcases h y hy with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> rfl

def hellos (s : Sid ℕ A) (j : ℕ) : List (ℕ × Msg ℕ A) :=
  (s.members.filter fun l => decide (l ≠ j)).filterMap fun l => framed s j l .hello

end JoinRun
end Gyre.Async
