import MoulinHelped.Adaptive.Proof.SaneStepNext
/-! # Moves keep the invariants -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α β : Type} {F D C : Finset (Party G)} {j : Party G}

variable {z z' : Stand G}
theorem Stand.Tidy.step (h : z.Tidy) (s : z.Steps z') : z'.Tidy := by
  have e : z'.fallen = z.fallen := congrArg List.toFinset s.1
  letI := Bad.of z.fallen
  have := Fallen.tidy_step h.tidy h.idle s.2
  exact ⟨s.1 ▸ h.nodup, e ▸ h.bears, e ▸ this.1, e ▸ this.2⟩
theorem Stand.Sane.step (fit : G.Fit) (h : z.Sane) (s : z.Steps z') : z'.Sane := by
  have e : z'.fallen = z.fallen := congrArg List.toFinset s.1
  letI := Bad.of z.fallen
  exact ⟨h.toTidy.step s, e ▸ Fallen.seen_step (h.toTidy.ok fit) h.tidy h.seen s.2⟩
theorem Stand.Tidy.grows (h : z.Tidy) (s : z.Steps z') : z.w.Grows z'.w :=
  letI := Bad.of z.fallen; Fallen.grows_step h.tidy s.2
end MoulinHelped.Adaptive
