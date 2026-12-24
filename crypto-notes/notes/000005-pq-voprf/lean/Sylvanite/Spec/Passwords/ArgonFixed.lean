import Sylvanite.Spec.Passwords.HardenArgon
/-! Argon2id as one function that the honest parties and the adversary share. -/
namespace Sylvanite.Pw
open Final
variable {G α : Type} {RG : G → Type}

/-- Functions into `digestBytes` bytes, and such a function in the place of Argon2id. -/
abbrev HardOut (_ : Arg) := List.Vector Byte num(digestBytes)
def hardOf (F : ∀ a, HardOut a) (c : Stretch) (salt y : Bytes) : Bytes := (F (c, salt, y)).toList

/-- As `stretched`, but all calls of Argon2id go to `hard` of `play`. -/
def Game.exposed (g : Game G RG α) : Game (G ⊕ Arg) (SumR RG fun _ => Bytes) α where
  σ := g.σ
  init := g.init
  step
    | .inl q, s => g.step q s
    | .inr a, s => (·, g.tick 1 s) <$> Comp.ask (R := Call.Ans) (.hard a.1 a.2.1 a.2.2)
  tick _ s := s
  judge := g.judge

end Sylvanite.Pw
