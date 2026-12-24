import Rime.Counted.Proof.Library.Programs.AlgTab
import Rime.Counted.Proof.Library.Programs.TopPartHard
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Nothing)
open scoped ENNReal
variable {Q : Type} {R : Q → Type}

def Refuses (E : Library) (U : Port Q R) (o : Q → Bool) (d : (x : Q) → R x) (c : Code) : Prop :=
  ∀ x v, ¬ o x → U.call x (.inl v) → Ev E v (d x) (U.reply x) c (2 ^ 20)

instance : Inj Empty := ⟨fun e => e.elim⟩
instance : Inj Lending.Forged := Part.inj_forged

end Rime.Counted.Library.Programs
