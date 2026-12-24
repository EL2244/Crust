import Sylvanite.Spec.Lemmas.Math.Quantum.Search
/-! The calls of a `GameX` on the compressed oracle and their answers. -/
open ENNReal
namespace Sylvanite

namespace Quantum

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {β : Type}
/-- The calls of a `GameX` and their answers. -/
abbrev XQ (R : Q → Type) (M : Reg Q) (β : Type) := (Op R M ⊕ AP R) ⊕ (Part R → β)
abbrev XR (β : Type) : XQ R M β → Type := SumR (SumR OpR APR) fun _ => β

end Quantum
end Sylvanite
