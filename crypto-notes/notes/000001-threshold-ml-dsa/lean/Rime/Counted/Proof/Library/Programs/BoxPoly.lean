import Common.Hops.Proof.Eval
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Model.Functions
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Programs.Box
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem conj_eq (x : Fin 256 → ℤ) : Rime.conj x = fun m => if m = 0 then x 0 else -x (0 - m) := by
  funext m; simp [Rime.conj]
theorem conj_made : Made 200 fun c => ∀ a E (x : Fin 256 → ℤ) w, table (sized a) x w →
    Ev E w (Rime.conj x) (table (sized (a + 1))) c (2 ^ 17) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by rw [conj_eq]; infer_instance)
      (fun _ t i => ⟨(t i).1, (t i).2.trans (by omega)⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

instance evTake {o : Out} [Fixed n] [h : Ev E v ((List.ofFn o).take n) (sized a) c m] : Ev E v (take n o) (sized a) c m := h
end Rime.Counted.Library.Programs.Box
