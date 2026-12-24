import Common.Hops.Proof.ExpandA.SwapBase
import Common.Hops.Proof.On
import Common.Hops.Proof.Tools
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Wide.Swap
open Classical Function Common
section
variable {I Q α Y Z Z' Z₀ β : Type} {R : Q → Type} {RY : Y → Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type}
theorem chance_same (Tl : Tools) (Γ : Game I R α) {B B' : I → Prog Q R α} (h : ∀ i, Quantum.Same (B i) (B' i)) : Γ.chance B = Γ.chance B' := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg ..) (chance_nonneg ..), Tl.valued, Tl.valued]
  congr 1; funext y; unfold val; rw [h]
theorem right_via (p : Prog (Y ⊕ Z) (Two RY V) β) : right (V₀ := V₀) p = p.via (ExpandA.Swap.beneath fun z => .ask (.inr z) .ret) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem leaves_via {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (leaves_true (r z)) fun v _ => ih v (h v)
end
end Shared.Gauss.Wide.Swap
