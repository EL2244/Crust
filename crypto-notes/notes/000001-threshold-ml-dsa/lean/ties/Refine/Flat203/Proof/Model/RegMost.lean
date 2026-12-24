import Refine.Flat203.Proof.Model.Length
import Aggregate.Registered.Statement.Systems
/-! # The code's bound on the words of a proof on registered keys -/
namespace Refine.Flat203.Reg

/-- The bound for the class y, elements of d words and digests of hw words. -/
def mostOpening (d hw : ℕ) (y : Aggregate.Registered.Sys) : ℕ :=
  y.tq * 136 + hw * mostSiblings 23 y.tq + d * (65 + 2 * (2 * (y.n + 6 + 3) + 6)) +
    y.second.queries * (8 * 2 ^ (y.n + 6 - y.second.n)) + hw * (1 + mostSiblings (y.second.n + y.second.rate) y.second.queries) +
    (d * (64 + 2 * (y.first.n + 1 + (y.n - y.lo))) +
      boundaryWords d hw 1 y.levels y.first.n y.first.rate y.first.queries (2 ^ (y.n - y.lo)))
@[inherit_doc mostOpening]
def most (d hw : ℕ) (y : Aggregate.Registered.Sys) : ℕ := 2 * (14 * 2 ^ y.r + 2 ^ 13) + mostOpening d hw y

end Refine.Flat203.Reg
