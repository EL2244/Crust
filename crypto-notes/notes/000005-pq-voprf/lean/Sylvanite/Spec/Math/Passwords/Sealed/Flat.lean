import Sylvanite.Spec.Math.Passwords.Crowd.Cast
import Sylvanite.Spec.Math.Passwords.LimitDefs
/-! The adversary with a cast layer built in, which also returns the layer's state. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Privacy
open Sylvanite.Comp hiding pure
variable {Leak G G' α : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

/-- The adversary with the layer built in, which also returns the layer's state. -/
noncomputable def Cast.full (C : Cast G RG G' RG') (A : Adv M Leak G' RG' α) : Adv M Leak G RG (α × C.ω T.CK T.St T.SK) :=
  Comp.prune do
    let l ← Comp.ask (R := Adv.R M Leak RG) (.inr (.inr ()))
    (fun o => (o.1, o.2.1)) <$> A.sim (C.handler T hard) (C.init, l, l.length)

end Sylvanite.Pw
