import NistP.Small.Rust.Closed
/-! # The programs of Closed have calls that end -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Taint NistP.Small.Rust

/-- The second part of `Watched` -/
def Ending (b : Build) (cpu a n : ℕ) (P : Program) : Prop := ∀ w ∈ ways a, Goes P (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) w.1 w.2.1 w.2.2
abbrev endingJobs (b : Build) (x : ℕ × ℕ × ℕ) (P : Program) : List Step.Job := (ways x.2.1).map (Step.going P (name x.2.1 x.2.2) (inputs (b.D x.1) x.2.1 x.2.2) (size (b.D x.1) x.2.1))
theorem ending_all {b l P} (h : Step.All l P (endingJobs b)) : ∀ x ∈ l, Ending b x.1 x.2.1 x.2.2 (P x) := fun x hx _ hw => (h x hx).goes (List.mem_map_of_mem hw)

end NistP.Small.Watch
