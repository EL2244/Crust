import Sylvanite.Spec.Uc.Functionality
/-!
What a simulator's steps cost: the hash queries of each call, and weights that count hash queries and values of the
random functions.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q O Leak E α : Type} {R : Q → Type} {M : Model Q R} {W : World Q R O} {free : Q → Prop}

/-- The hash queries of one call. -/
def SimQ.cost (cKey cLoad cBlind cEval cFin cVal : ℕ) : SimQ → ℕ
  | .key _ => 1 + cKey
  | .upkeep _ => cKey
  | .accept .. => cEval
  | .permit .. => cVal
  | .verdict .. => cVal
  | .load _ => cLoad
  | .start .. => cBlind
  | .finish .. => cFin
  | _ => 0

/-- Queries to the hash function. -/
def wQ : (E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ | .inl (.inr (.inl _)) => 1 | _ => 0
/-- Values of the random functions, read or bought. -/
def wP : (E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ | .inl (.inr (.inr _)) => 1 | .inr _ => 1 | _ => 0
end Sylvanite.Final.Uc
