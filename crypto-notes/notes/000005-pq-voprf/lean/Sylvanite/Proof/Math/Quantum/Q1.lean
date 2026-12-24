import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Proof.Math.Quantum.Block
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Spec.Lemmas.Math.Quantum.Q1
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.Q1
/-!
Under `Dep Good rel`, a call outside `rel` has cap `0`, a step toward bounding the weight one call moves from good
views to bad ones.
-/
open ENNReal
namespace Sylvanite.Quantum
open Privacy (Pr_eq_tsum Pr_le_one)
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type}

set_option linter.unusedSectionVars false
variable {Good : Part R → Prop} {rel : Q → Prop} {s : ℕ} {m : ℝ≥0∞}

theorem Dep.cap (h : Dep Good rel) {c : Q} (hc : ¬ rel c) (s) : Cap Good rel s c 0 := by
  intro p _ _
  rw [nonpos_iff_eq_zero, Pr, PMF.toOuterMeasure_apply_eq_zero_iff]
  exact Set.disjoint_left.2 fun u _ hu => hu (h c hc p _)

end Sylvanite.Quantum
