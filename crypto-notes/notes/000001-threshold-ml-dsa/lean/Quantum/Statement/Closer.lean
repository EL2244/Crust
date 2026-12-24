import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
/-! # Reductions around a program that lies near a quantum adversary

Theorems on programs with uniform coins speak of a program c near the adversary A, as Rational gives it. Closer says
that a reduction's code around c lies as near to the same code around A itself. -/
noncomputable section
namespace Quantum
open Classical Common
variable {Q α : Type} {R : Q → Type}

/-- Under every host and for every event, the chances differ by η at most. This is the last clause of Rational. -/
def Nearby (η : ℝ) (p p' : Prog Q R α) : Prop := ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) t (E : Set (α × σ)),
  |((lawWith host p t).toOuterMeasure E).toReal - ((lawWith host p' t).toOuterMeasure E).toReal| ≤ η
def Closer : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (K : Keeps R RG) (w : Wrap K I α β)
  (A : Attacker I Q R α) (p : I → Prog Q R α) o a j k q d h η, w.Ok o a k → A.Caps o j q d h →
  (∀ i, Nearby η (A.shadow i) (p i)) → Nearby η (w.run p) (aside K.ν ((A.wrap w).shadow ()))
end Quantum
