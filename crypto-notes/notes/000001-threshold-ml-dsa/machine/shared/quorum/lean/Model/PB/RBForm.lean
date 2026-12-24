import Model.PB.RfMain
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel

theorem stepB_form (E : Env) (cap : Caps) (k : FKey) (j : Nat) (hs : Short k.s) (hp : k.pass = true) (n i w) :
    StepB E cap k j (.form n i w) := Rf.step_form E cap k j hs hp n i w

theorem stepB_encResp (E : Env) (cap : Caps) (k : FKey) (j : Nat) (n i I x) :
    StepB E cap k j (.encResp n i I x) := Rf.step_encResp E cap k j n i I x

end E2E.PB
