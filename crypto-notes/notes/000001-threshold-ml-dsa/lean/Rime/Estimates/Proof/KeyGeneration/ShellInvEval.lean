import Common.Hops.Proof.Eval
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Keygen.Shell
open Classical Finset Function Common
variable {α β ι : Type}

@[simp] theorem asked_optionPure {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (a : α) :
    asked g (pure a : OptionT (Prog Z V) α).run = [] := rfl
@[simp] theorem asked_optionFail {Z : Type} {V : Z → Type} (g : (z : Z) → V z) :
    asked g (failure : OptionT (Prog Z V) α).run = [] := rfl

end Rime.Estimates.Keygen.Shell
