import Rime.Proof.Lemmas.Hints.Bridge

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.Hints

variable {ι Cl U1 Kt : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
  [DecidableEq Kt]

def Cmat (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) : Matrix (Kt × ι) (Cl × ι) ℝ :=
  fun p q => (mul (u p.1) q.1 p.2 q.2 : ℝ)

def Budget (mul : U1 → Cl → Matrix ι ι ℤ) (v : ι → ℝ) (lam : ℝ) (u : Kt → U1) : Prop :=
  ((diagonal fun q : Cl × ι => lam / v q.2) -
    Dl (Cmat mul u) (diagonal fun p : Kt × ι => v p.2)).PosSemidef

end Rime.Lemmas.Binding
