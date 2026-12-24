import Aggregate.Circuit.Statement.Fidelity.Instance


open Aggregate.Iop.Fidelity

namespace Aggregate.Iop.Mod.Fidelity.End

theorem numbers : NumbersStmt := by
  refine ⟨rfl, by decide +kernel, fun gm Ms st => ?_, by decide +kernel⟩
  rfl

end Aggregate.Iop.Mod.Fidelity.End
