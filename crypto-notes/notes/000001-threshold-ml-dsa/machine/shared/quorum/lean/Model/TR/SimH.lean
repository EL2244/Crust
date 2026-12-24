import Model.TR.SimB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

/-- A call of a dispute. -/
noncomputable def sHear (cd : Codec) (U : Setup) (nk cm : Nat) (σ : Sh K) (p : Party) (name : Y) (y : Hear) : SP K :=
  .get fun b => (loc cd nk cm σ (rhearBy (agreesS b) U σ.w p name y)).bind fun a => .ret (a, σ)

end E2E.TR
