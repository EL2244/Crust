import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Finset Function Common
open scoped ENNReal
variable {β : Type}
theorem support_fixed {Q : Type} {R : Q → Type} {E : β → Prop} (g : (x : Q) → R x) {p : Prog Q R β} (h : Leaves E p) :
    ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
end Graupel.Proof.Hops.Core
