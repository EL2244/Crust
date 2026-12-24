import Gyre.Async.Quantum.Statement.Seeded
import Gyre.Async.ReadsOn.Statement
/-! # Gyre on a log where the last verifier reads on, for quantum adversaries

The parties read SampleInBall on 256 bytes of `X.out`. The verifier of the forged signature reads on (`Fips204/ReadsOn`). -/
open Gyre.Async.Approval Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.ReadsOn.Quantum
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Gyre.Async.Quantum
open _root_.ReadsOn (whole)
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

/-- The bounds of `Ideal.Holds` on approvals and in the strong game, on each chance less the chance that the run ends with a short answer. -/
def Holds (p : Game.Setup L) (X : Fips204.Xof) (Ex : Game.Rho → Arith.Mat) (q d h a passes : ℕ) (𝒜 : Game.Adv L) : Prop :=
  let H := X.out; let ℬ := wrap p 𝒜; let close := Rule.Close p a (outer q d) (_root_.Quantum.inner h)
  ∀ᶠ S in Filter.atTop,
    close (wins p H (whole X) Ex S 𝒜 - finds p H Ex S 𝒜) (Rule.commitments p H Ex S ℬ forged + terms p H Ex (p.sim H S ℬ) passes) ∧
    close (winsStrong p H (whole X) Ex S 𝒜 - finds p H Ex S 𝒜) (Rule.Box.marks p H Ex S ℬ + Strong.terms p H Ex (p.sim H S ℬ) passes)
variable (L)
/-- The run gives the adversary a chance of each event at its end, among them the two wins and a short answer. -/
def Enters : Prop := ∀ (p : Game.Setup L) H Ex S (A : Seeded.Foe L) last,
  ∃ x, A.ChanceIn Solvers.calls (fun _ => Common.unif Common.Out) (fun 𝒜 => ofCoins (run p H Ex S (seeded 𝒜) last)) x
/-- The bound of `Seeded.Whole`, for the program that stands for the adversary in each game that gives it a chance. -/
def Whole : Prop := Enters L ∧ ∀ (p : Game.Setup L) X Ex (A : Seeded.Foe L) j q d h a passes, p.Ok → Blind p → 6 ≤ passes → Seeded.Counts A j q d h a →
  A.Joined Solvers.calls j q d h a fun 𝒜 => Holds p X Ex q d h a passes (seeded 𝒜)
end Gyre.Async.ReadsOn.Quantum
