import Sylvanite.Spec.Math.Passwords.Crowd.Cast
import Sylvanite.Spec.Math.Passwords.RaidLin
/-! From the whole web server to the raid: the raid with a look at the opened data key, and the layer that answers it. -/
namespace Sylvanite.Pw.Web
open Final Harden
/-! ### The raid with a look -/

/-- `look` shows the data key of the record that opened last, and `keep` sets the password with it. Each carries the
key that the caller expects, or `none` if the record was forged. -/
inductive Loud
  | call (q : Raid.Op)
  | look (x : Option Bytes)
  | keep (c : Cfg) (account : Bytes) (x : Option Bytes)

abbrev Loud.Ans : Loud → Type
  | .call q => q.Ans
  | .look _ => Bytes
  | .keep .. => Except Err Bytes

def zeros : Bytes := List.replicate 32 0
def pad (k : Bytes) : Bytes := if k.length = 32 then k else zeros

def mute : ∀ q : Raid.Op, q.Ans
  | .key | .corrupt _ | .steal _ => none
  | .load .. => false
  | .draw _ => ()
  | .send .. | .enrol .. | .verify .. | .rekey .. | .again .. | .deliver .. | .reply .. => .error .malformed

/-- Answers with the expected keys. It calls nothing more after a `look` at a forged record, or after a `keep` with one
that the raid accepts. -/
def quiet : Front Raid.Op Raid.Op.Ans Loud Loud.Ans where
  ω := Bool
  init := false
  step
    | .call q, w => if w then pure (mute q, w) else (·, w) <$> Comp.ask (R := Raid.Op.Ans) q
    | .look x, w => pure (x.getD zeros, w || x.isNone)
    | .keep c a x, w => if w then pure (.error .malformed, w) else
        (fun r : Except Err Bytes => (r, r.isOk && x.isNone)) <$>
          Comp.ask (R := Raid.Op.Ans) (.enrol c a (pad (x.getD zeros)) (pad (x.getD zeros)))

end Sylvanite.Pw.Web
