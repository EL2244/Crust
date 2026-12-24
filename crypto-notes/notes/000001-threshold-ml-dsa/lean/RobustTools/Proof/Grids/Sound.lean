import RobustTools.Proof.Grids.Rounds
import RobustTools.Proof.FormsNamed
/-! Accounts on grids are sound under hashed coins. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open RobustTools.Checks (said coin depth Used)
open SeedEngine.Proof.Chain (sq_le)
open scoped ENNReal

open Grids Grids.Form

theorem Grids.gridSound : GridSound := by
  intro G Name Dg _ _ claim ok own A Q game hQ
  have step (x : Name) (v : Dg → G.Hand) (g : Dg) (t : G.Talk) (e : G.Part) (c : Valid (claim x) → Caught (claim x) t (v g)) :
      mean (unif G.Coins) (fun a => ind (¬ (Valid (claim x) → Caught (claim x) (t ++ [(e, a)]) (v g)))) ≤ G.perCall := by
    by_cases valid : Valid (claim x)
    · simpa only [valid, true_implies] using (gridRounds G _ t _ ok own valid (c valid)).2 e
    · exact mean_le _ fun a _ => (ind_neg fun n => n fun k => absurd k valid).le.trans zero_le
  have := RobustTools.Proof.named_le (Caught := fun x (v : Dg → G.Hand) g t => Valid (claim x) → Caught (claim x) t (v g))
    (Wins := fun x v g t => Fooled (claim x) t (v g)) (fun _ _ _ _ => .inl rfl) step
    (fun x v g t c w => (gridRounds G _ t _ ok own w.1 (c w.1)).1 w) A Q hQ
  exact this.trans (add_le_add_right (sq_le _ _) _)

end RobustTools
