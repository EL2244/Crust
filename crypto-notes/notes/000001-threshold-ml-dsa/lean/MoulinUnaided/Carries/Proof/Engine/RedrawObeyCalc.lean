import Moulin.Proof.Engine.RedrawObeyCalc
import MoulinUnaided.Carries.Statement.Party
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {S S' : Hist G → Sent G → Prop} {P P' : Hist G → α → Prop} {hs hs' : Hist G}

variable {t : Task G} {j : Party G}

theorem ob_productsC {D : Scene G} (hD : D.t = t) {y pr} (hl : hs.length = 2) (hL : Late j hs)
    {f : Got G × Scene G → Steps G α} (hf : ∀ m r, (t.to.isSome → m.echo = some .four) →
      Ob (Tells t j) P (hs ++ [(m, r)]) (f (r, D.took 3 r))) : Ob (Tells t j) P hs (D.productsC j y pr >>= f) := by
  subst hD
  unfold Scene.productsC
  simp only [bind_assoc, pure_bind]
  refine Ob.guard fun _ => Ob.fly (hL.tells (by dsimp only; split <;> simp) (by dsimp only; split <;> simp) fun e => ?_)
    fun r _ => Ob.guard fun _ => hf _ r fun h => if_pos h
  refine ⟨?_, hl⟩
  by_contra h; simp only [if_neg h] at e; cases e
end Moulin.Engine.Redraw
