import Quantum.Statement.Rules
import Common.Prog
/-! # Small-range distributions with bounded depth

The counts are those of Rules, with J = j k calls in a routine and N = n + k h classical calls. The bound is in root form
and holds both ways. Against the root of SmallRangeRule's bound it
has the factor 6 (2 J sqrt(d q) + N)/(2 J q + N). So it is the better bound only if d is below q/36, and it is 6 times
worse at d = q. At q = 0 it is 10.9 N^(3/2)/sqrt M, where the root of the classical bound is at most N/sqrt(2 M). -/
noncomputable section
namespace Quantum
open Classical Common
def SmallRangeDepthRule : Prop := Each Bool fun o p j q d h => ∀ k n M : ℕ, 0 < M → let N := n + k * h
  SmallRange.Resists o p k n M (2 * Real.pi * √(3 * (2 * j * k * q + N) / M) * (2 * j * k * √(d * q) + N)) 0
end Quantum
