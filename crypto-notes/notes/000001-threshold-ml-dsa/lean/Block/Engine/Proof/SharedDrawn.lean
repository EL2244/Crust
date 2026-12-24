import Block.Engine.Proof.Drawn
import MoulinUnaided.Proof.EngineSharedDrawn
/-! # A written draw under shared matrices -/
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Alike Alike.lazy Alike.serve)
open Classical MoulinBlock.Engine _root_.Common
section
variable {Q Z σ β γ : Type} {RQ : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
variable {ν}
end
variable {G : Setup} {α : Type} {K : Rest G α} {R : Draw K} {lay : Task G → Layout G}
attribute [local irreducible] crs Alike in
theorem shared_drawn (h : R.Right lay) (ν ρ A) : (Shared.game ν ρ (R.after lay)).chance A = (Shared.game ν ρ (K.after lay)).chance A := by
  have refl {β} (p : Prog K.Z K.V β) : Alike K.ν p p := by unfold Alike; exact fun _ => rfl
  have a (x w) : Alike K.ν ((R.after lay).around x w) ((K.after lay).around x w) := by
    cases x; exacts [by unfold Alike; exact R.law_eq h _ w, refl _, refl _]
  refine MoulinUnaided.Engine.chance_of_laws (Alike.lazy (ν := K.ν) ?_ fun _ => none)
  simp only [Game.play, Hop.play, Shared.game, Shared.under, (Hop.plays.1 _ _ _).1]
  exact (refl _).bind fun y => (Alike.serve (fun x t => (Alike.serve a _ _).bind fun _ => refl _) _ _).bind fun _ => refl _
theorem claimSharedDrawn : ClaimSharedDrawn := fun G α K R ρ ν A hG hν hρ h => by
  rw [← shared_drawn h]
  refine Shared.realizes G K.face α ν (R.after ρ.lay) ρ A hG hν hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (R.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => ofLaw (PMF.map _ p)) (R.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
end MoulinBlock.Engine
