import Common.Hops.Proof.Eval
import Cost.Proof.Sim
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs.Ans
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
variable {α Q Q' Z : Type} {R : Q → Type} [Data Q'] {E : Library} {J : Port Q R}
  {b c c' : Code} {v w : Val} {m n ρ D a g : ℕ} {p : Prog Q R α} {r : Cost.Rep α}

theorem ex_yes (e : run E b v = pure (w, m)) (hw : w ≠ num 0) (h : Cost.Ex E 0 J v p r c n) : Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := ⟨by
  rw [run, e]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  rw [if_neg hw]
  exact h.out.right _ fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩
theorem ex_no (e : run E b v = pure (num 0, m)) (h : Cost.Ex E 0 J v p r c' n) : Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := ⟨by
  rw [run, e]
  change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
  rw [if_pos rfl]
  exact h.out.right _ fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩
end Rime.Counted.Library.Programs.Ans
