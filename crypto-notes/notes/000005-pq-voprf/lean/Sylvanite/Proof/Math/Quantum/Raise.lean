import Sylvanite.Spec.Lemmas.Math.Quantum.Raise
import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Oracle.Bridge
/-!
Typed reads of the composed oracle `β.toLocal.Φ H T` see the typed oracle `H`, so a program run through `β.read`
evaluates as it does on `H`.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Bridge
open Sylvanite.Comp Quantum Final
variable {Bq A Q G : Type} {R : Q → Type} {RG : G → Type} (β : Bridge Bq A Q R) {α σ : Type}

variable [Fintype A] [Nonempty A]

/-- Typed reads of the composed oracle see the typed oracle. -/
theorem eval_read_toLocal (H T) (q : Q) : (β.read q).eval (β.toLocal.Φ H T) = PMF.pure (H q) := by
  rw [eval_read]
  simp only [toLocal, dec_enc, Option.elim]
  exact congrArg (fun p => PMF.pure p.1) ((β.split q).apply_symm_apply _)

theorem eval_subst_read (H T) (c : Comp Q R α) :
    (c.subst β.read).eval (β.toLocal.Φ H T) = c.eval H :=
  eval_subst_of _ _ _ (β.eval_read_toLocal H T) c

end Sylvanite.Bridge
