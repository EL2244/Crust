import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Statement.HonestWhole
/-! # The premises on a whole batch can be met -/
noncomputable section
namespace Refine.SeedEngineFirm.Met
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Honest

/-- **A batch reaches its tally.** All preparers of a built batch go from Join to the reveal of its check, on a table that is sound and backs all
places. A line that multiplies repeats a past place, which shows its value and whose wire, if it keeps one, is shared. -/
def WholeMet : Prop := Words64 → ∃ aes P setup seed k T x D m r c, let U := preparers P
  Lawful aes ∧ Finished P ∧ OneSetup P.terms setup seed U k ∧ (∀ j ∈ members U, Either (k j)) ∧ Sited P ∧ Together aes k T P x D (some m) ∧
  (∀ j ∈ members U, (x j).done + 1 = r) ∧ revealIn P r = some c ∧ Sound T P c x ∧ (∀ s ∈ P.steps.val, Backs T P s) ∧
  ∃ a ∈ tallies P, ∃ t ∈ a.tests.val, ∃ i ∈ Slots.order t, Slots.Multiplies (line P i) ∧ ∃ s ∈ P.steps.val, Repeats (line P i) s ∧
    (∀ j ∈ members U, s.round.val ≤ (x j).done) ∧ Shows T s ∧ ∀ o ∈ s.out, SharedIn T P s.slot.val o.val

end Refine.SeedEngineFirm.Met
