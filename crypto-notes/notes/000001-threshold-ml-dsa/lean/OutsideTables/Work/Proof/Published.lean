import OutsideTables.Work.Statement.Published
import OutsideTables.Work.Proof.Whole
import MoulinTables.Statement.Published

/-! # The step to the published form of SelfTargetMSIS -/
noncomputable section
set_option exponentiation.threshold 600
namespace OutsideTables.Work
open Common Common.KeyOnly Common.Ladder Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)

attribute [local irreducible] Law.Calls in
theorem toPublished (deploys : Deploys) (joined : JoinedOnEngine) (counted : RequestCalls) (step : MoulinTables.ToPublished) : ToPublished := by
  refine ⟨?_, by norm_num [oracleLoss]⟩
  intro p F Y d cap W h r t a ok fit dev hM hh hm hD hA hc one hW C C' Cs sub few P calls
  dsimp only
  have J := (deploys p F Y _ _ _ ok).1 C C' Cs sub few
  obtain ⟨n₁, n₂⟩ := counts (p := p) one hW hm
  have main := ((joined p F C C' Cs (Y.rules C C') cap).2 d P _ W W W W W W _ _ a J fit dev hc fun w => (calls w).1).2
  have s := step.1 _ _ (counted p F C C' Cs (Y.rules C C') cap (MoulinTables.roundings 17) P h r t fun w => (calls w).2)
  have e := engine one hW hM hD hA ok.fields.2.1 ok.fields.2.2
  have u := rest (p := p) (cap := cap) one hW hh n₁ n₂
  unfold endTerm at main
  generalize OutsideTables.forger C Cs cap _ = B at main s ⊢
  generalize onMessagesShown _ Cs cap _ P = x at main ⊢
  refine (main.trans (join e u (collisions one hW n₁ n₂) (factors_le hM).2 (terms_nonneg ..) (Real.rpow_nonneg (by norm_num) _) (bits_nonneg a))).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (max_le_max_right _ (add_le_add_left s _)) (by positivity)) _

end OutsideTables.Work
