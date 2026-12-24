import Model.AR.SimB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

/-- A call of a dispute. -/
noncomputable def sHear (cd : Codec) (U : Setup) (nk cm : Nat) (σ : Sh K) (p : Party) (name : Y) (y : Hear) : SP K :=
  fun x => ((loc cd nk cm σ (rhearBy (agreesS x.2.L) U σ.w p name y)).bind fun a => .ret (a, σ)) x

end E2E.AR
