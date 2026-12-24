import Sylvanite.Spec.Passwords.HardenArgon
import Sylvanite.Spec.Math.Passwords.Yard.Defs
/-! The adversary at which the terms of Spec/Passwords/YardArgon.lean are taken. -/
namespace Sylvanite.Pw
open Final Final.Model Harden
variable {G G' K St SK : Type} {RG : G → Type} {RG' : G' → Type}

abbrev ArgAns (RG : G → Type) : G ⊕ Arg → Type := SumR RG fun _ => Bytes

def Act.route : ∀ a : Act G K St SK, Acts (G ⊕ Arg) (ArgAns RG) K St SK (a.Ans RG)
  | .game q => Acts.game (RG := ArgAns RG) (.inl q)
  | .own (.hard c s y) => Prod.fst <$> Acts.game (RG := ArgAns RG) (.inr (c, s, y))
  | .own c => Comp.ask (R := Act.Ans (ArgAns RG)) (.own c)
  | .again pk r => Acts.again pk r

def Cast.argued (C : Cast G RG G' RG') : Cast (G ⊕ Arg) (ArgAns RG) (G' ⊕ Arg) (ArgAns RG') where
  ω := C.ω
  init := C.init
  step
    | .inl q, w => (C.step q w).subst Act.route
    | .inr a, w => (fun o => (o.1, w)) <$> Acts.game (RG := ArgAns RG) (.inr a)

variable [Raid.Channel]

namespace Web
/-- As `quiet`, and no call of Argon2id after the first forgery. -/
def quietA : Front (Raid.Op ⊕ Arg) (ArgAns Raid.Op.Ans) (Loud ⊕ Arg) (ArgAns Loud.Ans) where
  ω := Bool
  init := false
  step
    | .inl q, w => (quiet.step q w).subst fun x => Comp.ask (R := ArgAns Raid.Op.Ans) (.inl x)
    | .inr a, w => if w then pure ([], w) else (·, w) <$> Comp.ask (R := ArgAns Raid.Op.Ans) (.inr a)

end Web

namespace Yard
open Web
variable {Leak : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (T : Scheme Bytes H Leak)
  (hard : Stretch → Bytes → Bytes → Bytes)

/-- The adversary of the raid. -/
noncomputable def thiefA {α} (tenant : Bytes) (A : Adv M Leak (Op ⊕ Arg) (ArgAns Op.Ans) α) :
    Adv M Leak (Raid.Op ⊕ Arg) (ArgAns Raid.Op.Ans) α := quietA.adv ((cast shape tenant).argued.adv T hard A)

end Yard
end Sylvanite.Pw
