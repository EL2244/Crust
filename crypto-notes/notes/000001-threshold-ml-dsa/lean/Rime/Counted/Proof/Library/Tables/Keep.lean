import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.Programs.AlgTab
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Library.Tables.Keep
open Classical Function Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Layer)
open scoped ENNReal
variable {E : Library}

def keep (v : Code) : Code := .pair .fst (.pair .snd (.comp v .snd))
theorem run_keep {v : Code} {w u : Val} {m : ℕ} (h : run E v w.snd = pure (u, m)) :
    run E (keep v) w = pure (pair w.fst (pair w.snd u), m + 6) := by
  have e : run E (.comp v .snd) w = pure (u, 1 + m + 1) := by rw [run]; exact (congrArg (Prog.bind · _) h).trans rfl
  rw [keep, run, run, run, e]
  exact congrArg (fun n => Prog.ret (_, n)) (by omega)

end Rime.Counted.Library.Tables.Keep
