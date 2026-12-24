import Refine.Aggregate.Proof.Bound
import Refine.Aggregate.Proof.Calls.Main
import Refine.Aggregate.Proof.Check.Signers
import Refine.Aggregate.Proof.Lists
import Refine.Aggregate.Proof.Small
import Refine.Aggregate.Proof.SmallEq
open Refine.Aggregate.Check

/-! # The top theorems -/

namespace Refine.Aggregate

theorem refines : Claim :=
  ⟨made, filled, trusted, written, weighed, listing, paired, compared, loads,
    opened, accessors, verified, verifiedEach, foreign, refined, apart, registered, rebuilt, screened⟩

theorem carried : Carried := carried_of loads refined

theorem carriedWhole : CarriedWhole := carriedWhole_of loads refined registered

theorem bound : Bound := bound_of carriedWhole

theorem counts : Counts := counts_of carriedWhole

end Refine.Aggregate
