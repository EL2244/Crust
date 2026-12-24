import Ml87.Glaze.MoulinUnaided.Proof.Engine
import Ml87.Glaze.MoulinUnaided.Proof.EngineDrawnSpec
import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
-- A copy of `MoulinUnaided.Proof.EngineDrawn`, cut to what is used here, with no constant changed.
/-! # A written draw meets the same rules -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
variable {G : Setup} {α : Type} {K : Rest G α} {R : Draw K} {lay : Task G → Layout G}

theorem Draw.law_eq (h : R.Right lay) (x : K.Call) (z : K.St) (T : Tab K.V) :
    lazyT K.ν (R.functionality lay x z) T = lazyT K.ν (K.functionality lay x z) T := by
  rcases x with x | ⟨_ | v, ⟨ρ, y⟩ | ⟨a, u, out⟩⟩ <;> try rfl
  simp only [Draw.functionality, Rest.functionality]
  split_ifs with c
  · rw [lazyT_map, h v a u out z.2 z.1 T c.1 c.2, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun u' => ?_)
    show _ = lazyT K.ν (K.handOver v (a.entry u' out) z) T
    rw [Rest.handOver, if_pos (show K.takes (a.entry u' out).t z.1 from c.1), lazyT_map]
  · rfl
theorem claimDrawn : ClaimDrawn := fun G α K R ρ A hG hρ h => by
  refine realizes G K.face α (R.after ρ.lay) ρ A hG hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (R.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => ofLaw (PMF.map _ p)) (R.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
end MoulinUnaided.Engine
