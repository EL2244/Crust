import NistP.Small.Check.Call
import Isa.Reach
/-! # What is stated of a whole call -/
namespace NistP.Small
open Isa Isa.Core Isa.X86

/-- The call ends for all inputs, keeps to its regions, returns, and relates inputs and results by spec. -/
def PublicCall (env : Env) (p : Program) (A : Abi) (g : Call) (spec : List W → List W → Prop) : Prop :=
  ∃ c, ValidR env p c (fun _ => True) spec ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c

end NistP.Small
