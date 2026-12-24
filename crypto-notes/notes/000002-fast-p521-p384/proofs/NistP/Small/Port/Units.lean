import NistP.Small.Check.Core
import NistP.Small.Text.Extends
import NistP.Small.Step.Start
import NistP.Kernel.For.Chain
/-! # The units of a text, job by job -/
namespace NistP.Small.Port
open NistP.Edge NistP.Edge.Sym NistP.Small.Text

def jobAt (P : Program) (T : Word.Table) (jobs : List Job) (k : ℕ) : Bool := jobs[k]?.all (checkJob (base P) T ((jobs.take k).map (·.sum)))

theorem checkJobs_of {B T} : ∀ (l : List Job) (s : List Sum), (∀ k j, l[k]? = some j → checkJob B T (s ++ (l.take k).map (·.sum)) j = true) → checkJobs B T s l = true
  | [], _, _ => rfl
  | j :: l, s, h => by
    rw [checkJobs, Bool.and_eq_true]
    exact ⟨by simpa using h 0 j rfl, checkJobs_of l _ fun k i e => by simpa using h (k + 1) i e⟩

theorem units_of {P T jobs m n} (w : Word.wfTable 0 T = true) (e : jobs.length = m) (h : ∀ i < n + 1, ∀ k ∈ Step.part i (n + 1) (List.range m), jobAt P T jobs k = true) : unitsOk P T jobs = true := by
  refine Bool.and_eq_true_iff.2 ⟨w, checkJobs_of _ _ fun k j ej => ?_⟩
  obtain ⟨i, hi, p⟩ := Step.parts_cover n.succ_pos k (List.mem_range.2 (e ▸ (List.getElem?_eq_some_iff.1 ej).1))
  simpa [jobAt, ej] using h i hi k p

end NistP.Small.Port
