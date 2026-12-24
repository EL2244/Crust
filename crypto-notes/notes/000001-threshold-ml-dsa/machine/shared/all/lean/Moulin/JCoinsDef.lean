import Moulin.JTied
import Moulin.JRedDef
/-! The game on the code, with the strict verifier, over the oracle on Pt, and with the coins of a set-up read from it. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section
variable (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad)
def stepP (w : World Lang.Store) : Cmd XQ → Prog Pt Big (Threshold.Ans × World Lang.Store)
  | .make p => if Honest W p ∧ w.ek p = none then .ask (.key (party p)) fun x => .ask (.hedge (party p)) fun y =>
      (onto (askE E pad) ((code .make).events [[], [], [], [], [], bytesOf x.y ++ bytesOf y.y])).map fun l => let o := (replies l).headD ([], [])
        (.seen (l.map (see (codeMachine code))),
          { w with ek := E2E.upd w.ek p (some o.1), secret := E2E.upd w.secret p o.2, flag := w.flag || l.any (·.isFault) || ¬ orderly l })
    else .ret (.seen [], w)
  | q => onto (askE E pad) (step (codeMachine code) W w q)
def gameP (A : Adv XQ) : Prog Pt Big Bool :=
  (A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (won (codeMachine code) W r.2 Orc.strict r.1)
end
end Threshold.Moulin
