import Sylvanite.Spec.Passwords.Front
import Sylvanite.Spec.Passwords.Limit
import Sylvanite.Spec.Math.Passwords.InstCore
/-! Games behind a layer: the game with the layer built in. -/
namespace Sylvanite.Pw
open Final Sylvanite.Comp
variable {K St SK G G' α : Type} {RG : G → Type} {RG' : G' → Type}
/-- The game with the layer built in. -/
def Game.through (g : Game G RG α) (F : Front G RG G' RG') : Game G' RG' α where
  σ K St SK := F.ω × g.σ K St SK
  init := (F.init, ·) <$> g.init
  step q s := (fun o => (o.1.1, o.1.2, o.2)) <$> (F.step q s.1).sim g.step s.2
  tick n s := (s.1, g.tick n s.2)
  judge a s := g.judge a s.2

end Sylvanite.Pw
