import MoulinUnaided.Carries.Proof.Engine.All
import MoulinUnaided.Carries.Statement
import MoulinUnaided.Proof.EngineDrawn
/-! # A written draw meets the same rules -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
variable {G : Setup} {α : Type} {K : Rest G α} {R : Draw K} 

theorem claimDrawnC : ClaimDrawnC := fun G α K R ρ A hG hρ h => by
  refine realizesC G K.face α (R.after ρ.lay) ρ A hG hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (R.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => ofLaw (PMF.map _ p)) (R.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
end MoulinUnaided.Engine
