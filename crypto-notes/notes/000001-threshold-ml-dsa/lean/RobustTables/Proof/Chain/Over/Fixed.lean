import RobustTables.Proof.Chain.Over.FixedLeft
import RobustTables.Proof.Chain.Over.FixedRight

/-! # It suffices to compare the games under fixed oracles -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
open Batch.Over.Norm

theorem fixedGames : Fixed := fun _ _ _ _ _ _ _ _ _ X code N _ T ν P h => by
  rw [Flat.left_lazy, Flat.right_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (compare (All.law ν) Sum.inl_injective (d₁ := fun _ v => v) (fun _ => (PMF.map_id _).symm)
    rename_inj (law_rename ν) (lazy_tabL ν T.joined.names _) (lazy_tabR ν T.joined.names _) fun G => ?_)
  simp only [famL_lay T.joined.names, famR_keyed T.joined.names, Flat.left_fixed, Flat.right_fixed]
  refine (mean_comm _ _ _).le.trans (le_trans (mean_mono _ fun ts _ => ?_) (mean_comm _ _ _).le)
  refine (mean_comm _ _ _).le.trans (le_trans (mean_mono _ fun ws _ => ?_) (mean_comm _ _ _).le)
  exact h _ _ _ _ (shared_split G)

end RobustTables.Chain.Onto
