import Sylvanite.Spec.Math.Passwords.Sealed.Flat
import Sylvanite.Spec.Math.Passwords.WebRaid.HallDefs
/-! The adversary with a layer built in, which also returns the layer's state. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden Privacy Web
open Sylvanite.Comp hiding pure
variable {Leak G G' α : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
/-- `Front.adv`, which also returns the layer's state. -/
def Front.full (F : Front G RG G' RG') (A : Adv M Leak G' RG' α) : Adv M Leak G RG (α × F.ω) :=
  A.sim (R' := Adv.R M Leak RG) (fun
    | .inl q, w => (·, w) <$> Comp.ask (R := Adv.R M Leak RG) (.inl q)
    | .inr (.inl q), w => (F.step q w).subst fun q => Comp.ask (R := Adv.R M Leak RG) (.inr (.inl q))
    | .inr (.inr u), w => (·, w) <$> Comp.ask (R := Adv.R M Leak RG) (.inr (.inr u))) F.init

end Sylvanite.Pw
