import Rime.Estimates.Proof.ExpandA.Exact
noncomputable section
namespace Rime.Estimates.Wide.Swap
open Classical Function Shared.Games Common
section
variable {I Q α Y Z Z' Z₀ β : Type} {RY : Y → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem right_via (p : Prog (Y ⊕ Z) (Two RY V) β) : right (V₀ := V₀) p = p.via (beneath fun z => .ask (.inr z) .ret) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | z <;> exact congrArg (Prog.ask _) (funext ih)
end
section
variable {Y Z β : Type} {RY : Y → Type} {V : Z → Type} (c : Homes V)
def spot (z : Z) : Option (Key × (Mat → V z)) → Key ⊕ Z | some x => .inl x.1 | none => .inr z
def spotted (z : Z) : (o : Option (Key × (Mat → V z))) → Apart V (spot z o) → V z | some x, v => x.2 v | none, v => v
def apartAt (z : Z) (o : Option (Key × (Mat → V z))) : Prog (Key ⊕ Z) (Apart V) (V z) := spotted z o <$> call (spot z o)
def apart (z : Z) : Prog (Key ⊕ Z) (Apart V) (V z) := apartAt z (c z)
def lift : (y : Y ⊕ Z) → Prog (Y ⊕ Spot ⊕ Key ⊕ Z) (Two RY (Seen' V)) (Two RY V y) := beneath fun z => (apart c z).via up
end
end Rime.Estimates.Wide.Swap
