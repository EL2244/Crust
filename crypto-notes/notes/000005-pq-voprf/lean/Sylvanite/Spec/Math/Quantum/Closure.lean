import Sylvanite.Spec.Lemmas.Math.Quantum.Closure
/-!
Helpers for quantum programs: a classical translation of the classical calls, and a handler that keeps programmed
entries aside.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Y Y' : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q} {τ : Type}
variable [DecidableEq Q] [∀ q, Nonempty (R q)]

/-- A classical translation of the classical calls. -/
def onCalls (k : ∀ y, τ → Comp Y' RY' (RY y × τ)) :
    ∀ x : Op R M ⊕ Y, τ → Prog R M Y' RY' (SumR OpR RY x × τ)
  | .inl o, t => (·, t) <$> ask (Q := Op R M ⊕ Y') (R := SumR OpR RY') (.inl o)
  | .inr y, t => liftR (k y t)

/-- Programmed entries kept aside. -/
noncomputable def patch : ∀ x : AP R, Log Q R → Comp Q R (APR x × Log Q R)
  | .ask q, P => match P.get q with
    | some r => .pure (r, P)
    | none => (·, P) <$> ask q
  | .prog q r, P => .pure ((), ⟨q, r⟩ :: P)

end Sylvanite.Quantum
