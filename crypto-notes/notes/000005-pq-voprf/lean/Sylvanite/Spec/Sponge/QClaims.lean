import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Sponge.Quantum
import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Sponge.Lift
/-! The model with one fixed permutation, queried in superposition, and hash queries answered by the sponge over it. -/
open ENNReal
namespace Sylvanite
open Final Quantum

namespace Sponge
variable {M R C Leak : Type} (S : Sponge M R C) [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] [DecidableEq M] (W : Reg (PermQ (R × C)))

/-- The model with the one permutation `π`, queried in superposition. -/
noncomputable def qunder (π : Equiv.Perm (R × C)) : Model M fun _ => R :=
  { S.qrpm W with
    σ := Ket W.W
    init := .pure W.init
    step
      | .inl o, ψ => (step Comp.ask (.inl o) ψ).eval (R := PR R C) (PermQ.ans π)
      | .inr m, ψ => .pure (S.hash π m, ψ) }

end Sponge

end Sylvanite
