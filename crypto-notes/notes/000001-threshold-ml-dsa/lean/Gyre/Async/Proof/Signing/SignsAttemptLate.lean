import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunTrue
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.JoinRun
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

theorem valsAt_valsOn (V : Step → List A) {L : List Step} {u : Step} (hu : u ∈ L) : valsAt (valsOn V L) u = V u := by
  induction L with
  | nil => cases hu
  | cons a L ih =>
    by_cases e : u = a
    · subst e; simp [valsAt, valsOn]
    · have : (u == a) = false := by simpa using e
      rw [← ih ((List.mem_cons.1 hu).resolve_left e)]
      simp only [valsAt, valsOn, List.map_cons, List.lookup_cons, this]

end Gyre.Async.JoinRun
