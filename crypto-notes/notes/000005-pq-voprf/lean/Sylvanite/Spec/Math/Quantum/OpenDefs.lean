import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
/-!
Definitions for opening inputs lazily: groups and points of inputs with a rule that picks an element, the input of a
group with a given point, and the unitary of a permutation.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- Groups and points of inputs, and a rule that picks an element of a finite set. -/
structure Points (R : Q → Type) (G P : Type) where
  grp : Q → G
  pt : ∀ c, R c → P
  pick : Set Q → Option Q
  pick_mem : ∀ s c, pick s = some c → c ∈ s
  pick_none : ∀ s : Set Q, s.Finite → pick s = none → s = ∅

variable {G P : Type}
/-- The unitary of a permutation, as an instrument. -/
noncomputable def Instr.perm {W : Type} [Fintype W] [DecidableEq W] (e : Equiv.Perm W) : Instr W where
  n := 1
  K _ := Matrix.of fun w v => if w = e v then 1 else 0
  sum := by
    ext v v'
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

namespace Points
variable (X : Points R G P)

/-- The input of group `g` whose known value gives the point `a`. -/
def find (g : G) (a : P) (p : Part R) : Option Q :=
  X.pick {c | X.grp c = g ∧ ∃ r, p c = some r ∧ X.pt c r = a}

end Points
end Sylvanite.Quantum
