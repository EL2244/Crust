import Moulin.Proof.Majority.Roster.FlatBookBase
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task)
variable {β γ Q : Type} {R : Q → Type}

def Only (ok : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask q k => ok q ∧ ∀ r, Only ok (k r)
theorem Only.bind {ok : Q → Prop} {p : Prog Q R β} {k : β → Prog Q R γ} (h : Only ok p) (hk : ∀ a, Only ok (k a)) : Only ok (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | draw q f ih => exact fun b => ih b (h b)
  | ask q f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {ok : Q → Prop} {p : Prog Q R β} (f : β → γ) (h : Only ok p) : Only ok (f <$> p) := h.bind fun _ => trivial
end MoulinUnaided.Whole.Marking
