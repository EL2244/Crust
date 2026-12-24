import Gyre.Band.Engine.Proof.Good
/-! # The circuit with wide masks is a good circuit -/
namespace Gyre.Band.Engine

/-- The circuit with wide masks meets what the engine needs. -/
theorem bandIsGood : Nonempty band.Good := ⟨good⟩
end Gyre.Band.Engine
