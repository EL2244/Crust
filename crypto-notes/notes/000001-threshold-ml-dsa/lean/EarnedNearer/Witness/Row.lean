import EarnedNearer.Witness.RowClaims
import EarnedNearer.Witness.Gains
import EarnedNearer.Main
/-! # The masked sum in numbers -/
noncomputable section
namespace EarnedNearer.Witness
open Classical Finset Real Common

theorem atRow : AtRow := by
  intro A hA V h1 h2 w v p hv hp
  obtain ⟨F, c, g, -⟩ := gains
  have hV : ∀ j, 0 < V j := by
    rintro (j | j)
    exacts [lt_of_lt_of_le (by norm_num) (h1 j), lt_of_lt_of_le (by norm_num) (h2 j)]
  refine (Main.maskedSum _ _ (barA A) V choice 70 1.1757 9 3 F hV (hA V h1 h2) w v p
    (fun i => (F.clip_mono (sqrt_nonneg _) (hv i)).trans c) hp).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  refine (sum_le_sum fun i _ => ((F.gamma_rises (sqrt_nonneg _) (hv i) c).2.trans g)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin]; norm_num
end EarnedNearer.Witness
