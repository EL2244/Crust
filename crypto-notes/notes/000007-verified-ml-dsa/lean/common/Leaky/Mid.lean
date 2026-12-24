import Leaky.RedDef
import Signer.Mid
/-! The game of one key. -/
namespace MlDsa.Signer.Leaky
open Skel Skel.Q Classical Spec
open Problems (Y)

/-- One key: further commands make do nothing, and the key is not given away. -/
noncomputable def step1 (w : World) (c : Cmd) : Orc (Ans × World) :=
  match c with
  | .make => if w.keys = [] then step exec w c else .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail
  | _ => step exec w c
variable {G : Reg XQ Y}
noncomputable def gameMu (strong : Bool) (A : AdvQ G) : QP G XQ Y Bool :=
  (A.via step1 (fun _ => []) {}).bind fun r => .ofProg (wonMu strong r.1 r.2)
end MlDsa.Signer.Leaky
