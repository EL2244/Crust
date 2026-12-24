import MoulinHelped.Live.Attempt
/-! # A bound on the chance that an attempt fails, for most matrices and keys -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Moulin.Proof Classical Shared.Games
open scoped ENNReal

/-- Under the matrix A and the key k, each attempt fails with chance at most ρ. -/
def FailsAt (ρ : ℝ≥0∞) (A : Mat) (k : Pair) : Prop :=
  ∀ (G : Setup) (π : Past G) rho i, π.Ok → InRange k → Passes Class.c32.row k → π.fails rho A k i ≤ ρ
/-- For all but a share ε of matrices and keys, an attempt fails with chance at most ρ. -/
def FailsFit (ρ ε : ℝ≥0∞) : Prop :=
  Common.mean (unif Mat) (fun A => Common.mean keyLaw fun k => ind (Passes Class.c32.row k ∧ ¬ FailsAt ρ A k)) ≤ ε
end MoulinHelped.Live
