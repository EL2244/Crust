import Ml87.Glaze.Groups.Proof.Key.Embeds
import Ml87.Glaze.Centred.JointTest.Main
/-! # The end of the reduction -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.KeyOnly JointTest Classical Function NormalForm

theorem _root_.Glaze.Game.Joined.ends : Ends := fun ρ row U B => by
  have split := (JointTest.ends _ B).1 (shownDeal U)
  let G : Deal ρ → Rho × Mat → Common.Vec 8 Fq → P Prop := fun o a t => accepting B o a (t + image a.2 o.secret)
  have real : keyOnly (shownDeal U) B = Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (image a.2 (d.hidden U))) := by
    change (mean (Common.unif (Rho × Mat)) fun a => mean (shownDeal U) fun d => passes (accepting B d.1 a (image a.2 d.2))).toReal =
      (mean (Common.unif (Rho × Mat)) fun a => mean (deal ρ) fun d => passes (G (seen U d) a (image a.2 (d.hidden U)))).toReal
    simp only [shownDeal, keyed, mean_map, G, ← image_add, ← secret_split]
  have gap : decides (shownDeal U) (accepting B) = keyOnly (shownDeal U) B -
      Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (← sample (Common.unif _))) := by
    refine congrArg (keyOnly (shownDeal U) B - ENNReal.toReal ·) (?_ : (mean (Common.unif (Rho × Mat)) fun a => mean (shownDeal U) fun d =>
      mean (Common.unif _) fun t => passes (accepting B d.1 a t)) = mean (Common.unif (Rho × Mat)) fun a => mean (deal ρ) fun d => mean (Common.unif _) fun t => passes (G (seen U d) a t))
    simp only [shownDeal, keyed, mean_map, G]
    exact mean_congr _ fun a _ => mean_congr _ fun d _ => (mean_unif_equiv (.addRight (image a.2 (seen U d).secret)) fun t => passes (accepting B (seen U d) a t)).symm
  have known : (shownDeal U).map (·.1) = (deal ρ).map (seen U) := by simp only [shownDeal, keyed, PMF.map_comp]; rfl
  rw [gap, known] at split
  refine real.trans_le (((embeds ρ (keys_class row) U G).1).trans (mul_le_mul_of_nonneg_left (add_le_add_right (by linarith) _) (by positivity)))

end Glaze.Game.Joined.Groups
