import Sylvanite.Spec.QuantumThin
/-! The carve of a thin extractor beside a second oracle, whose outer oracle is the sum of both. -/
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Quantum

namespace ProofSys
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit} (E : P.Thin)
variable {Q₂ : Type} {R₂ : Q₂ → Type}

/-- Beside a second oracle: the outer oracle is the sum of both. -/
def Thin.carve : Carve (SumR P.R R₂) E.T E.D where
  src := Sum.elim E.src fun _ => none
  put | .inl q, d, _ => E.val q d | .inr _, _, r => r

end ProofSys

end Sylvanite
