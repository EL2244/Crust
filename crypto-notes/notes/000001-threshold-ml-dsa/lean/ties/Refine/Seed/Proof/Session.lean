import Refine.Seed.Proof.Session.Steps

/-! # The session of the code refines the machine -/

namespace Refine.Seed.Session.Proof

theorem claim : Claim :=
  ⟨fun {_} => ⟨new, round, stops, finish, tells, table_reads⟩, reads_back, one_to_one, encodings, one_plan, plan_fits⟩

end Refine.Seed.Session.Proof
