import NistP.Small.Rust.Closed
/-! # The listed cases of the watcher on a curve with routines -/
namespace NistP.Small.Watch
open NistP.Small.Rust

/-- The calls that read CHOICE; ecdh with the seed as known and with all that comes of it as secret; in C also a curve that is unfit, and no seed. -/
def routed (cpu : ℕ) (inC : Bool) : List (ℕ × ℕ × ℕ × Mode) := [(cpu, 0, 0, .kept), (cpu, 1, 0, .kept), (cpu, 2, 64, .kept), (cpu, 2, 128, .kept), (cpu, 1, 0, .known), (cpu, 1, 0, .derived)] ++
  if inC then [(cpu, 0, 0, .unfit), (cpu, 1, 0, .unfit), (cpu, 2, 64, .unfit), (cpu, 1, 0, .null)] else []
theorem steadies {b : Build} {l P} (h : Step.All l P b.jobs) : ∀ x ∈ l, b.Steady x.1 x.2.1 x.2.2 (P x) := fun x hx => Build.steady (h x hx)

end NistP.Small.Watch
