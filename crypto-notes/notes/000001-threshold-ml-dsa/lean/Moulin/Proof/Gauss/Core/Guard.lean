import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Function Common
open scoped ENNReal

namespace Mix
theorem leaves_fixed {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_any {Z α β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
end Mix
end Shared.Gauss.Core
