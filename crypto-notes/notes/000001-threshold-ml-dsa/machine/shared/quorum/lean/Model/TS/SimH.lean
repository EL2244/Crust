import Model.TS.SimB
namespace E2E.TS
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open E2E.TR
variable {K : Kem1}

/-- A call of a dispute. -/
noncomputable def sHear (cd : Codec) (U : Setup) (nk cm : Nat) (σ : Sh K) (p : Party) (name : Y) (y : Hear) : SP K :=
  .get fun b => (loc cd nk cm σ (rhearBy (agreesS b) U σ.w p name y)).bind fun a => .ret (a, σ)

end E2E.TS
