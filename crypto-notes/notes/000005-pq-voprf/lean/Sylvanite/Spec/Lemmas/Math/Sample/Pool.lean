import Sylvanite.Spec.Math.Sample.Defs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sample
/-! The two equations of `words`. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample PMF

@[simp] theorem words_zero : words 0 = PMF.pure [] := by rw [words_eq, iid_zero]

theorem words_succ (n : ℕ) : words (n + 1) =
    (uniformOfFintype (BitVec 64)).bind fun w => (words n).map (w :: ·) := by
  rw [words_eq, words_eq, iid_succ]

end Sylvanite.Sample
