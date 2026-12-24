import Prob.Base
/-! The lower tail of a binomial law. -/
namespace MlDsa.Complete

/-- The chance of fewer than k successes in n trials of chance e. -/
def below (e : Rat) : Nat → Nat → Rat
  | 0, _ => 0
  | _ + 1, 0 => 1
  | k + 1, n + 1 => (1 - e) * below e (k + 1) n + e * below e k n
end MlDsa.Complete
