import Sylvanite.Spec.Math.Quantum.PrfInto
import Sylvanite.Spec.Math.Quantum.PrfTrans
/-! One run of the keys phase, read on the oracle of strings and typed queries. -/
open ENNReal
namespace Sylvanite

namespace Final.QPrf
open Quantum Suite Seeding Function
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

def into : Into (R₂ C N) (TR C N) where
  img
    | .inl q => ⟨.inr (.inl (.inl q)), .refl _⟩
    | .inr (.inl q) => ⟨.inr (.inl (.inr (.inr q))), .refl _⟩
    | .inr (.inr q) => ⟨.inr (.inr q), .refl _⟩
  inj := by rintro (q | q | q) (q' | q' | q') e <;> cases e <;> rfl

variable {C N}

variable (T : Setting C N)

noncomputable def mk₂ : Comp (Q₂ C N) (R₂ C N) (Made C N) :=
  (typed T.W (attempts T.W) T.Good).make.subst (ask₂ C N)

end Final.QPrf
end Sylvanite
