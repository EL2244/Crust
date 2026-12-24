import Refine.Seed.Proof.Batch.Round
import Refine.Seed.Proof.Batch.Void
import Refine.Seed.Proof.Batch.Ends
import Refine.Seed.Proof.Batch.Params

/-! # A member of a batch refines the machine -/

namespace Refine.Seed.Batch.Proof

theorem claim : Claim :=
  ⟨fun {_} => ⟨new, round, void, finish, stops, tells, other⟩, reads_back, handed, affine, one_to_one, plan_fits, collides, one_plan⟩

end Refine.Seed.Batch.Proof
