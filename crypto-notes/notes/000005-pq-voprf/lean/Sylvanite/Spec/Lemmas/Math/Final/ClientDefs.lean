import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! Bounds on the hash queries of the clients' calls. -/
open ENNReal
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type}
namespace Scheme
variable (S : Scheme Q R Leak)

/-- Bounds on the hash queries of the clients' calls. -/
structure ClientCosts (cL cB cF : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).QBound cL
  stored : ∀ sh r, (S.stored sh r).QBound cL
  blind : ∀ k t xs, (S.blind k t xs).QBound cB
  finalize : ∀ st r, (S.finalize st r).QBound cF

end Scheme
end Sylvanite.Final
