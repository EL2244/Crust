import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
open scoped ENNReal
variable {β : Type}
theorem leaves_any' {Q α : Type} {R : Q → Type} {E : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves E (f a)) :
    Leaves E (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_weaken {Q : Type} {R : Q → Type} {E E' : β → Prop} {p : Prog Q R β} (h : Leaves E p) (i : ∀ a, E a → E' a) :
    Leaves E' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem support_fixed {Q : Type} {R : Q → Type} {E : β → Prop} (g : (x : Q) → R x) {p : Prog Q R β} (h : Leaves E p) :
    ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
end Shared.Gauss.Core
