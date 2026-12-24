import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Statement.HonestRun
/-! # The premises on a whole run can be met -/
noncomputable section
namespace Refine.SeedEngineFirm.Met
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)
open Honest

/-- **The premises of RunPasses, RunWiresShared and RunRowsHold.** All parties of a built run go from its start to the reveal of its check. A line
of this check multiplies and is the row of a past kept place, whose dot reads a given wire with the value one. The witness has no
early place, level or copied line. -/
def RunMet : Prop := Words64 → ∃ aes P k T x D m r c, ∃ b : Bytes, let U := preparers P
  Lawful aes ∧ Grew P ∧ Proceeds aes k T P x D (some m) ∧ (∀ j ∈ members U, (x j).done + 1 = r) ∧ revealIn P r = some c ∧ Valued T P ∧
  GivenBefore T P r ∧ WiredBefore T P r ∧ (∀ t ∈ (tallies P)[c]!.tests.val, RowsIn T P t (Builder.IsCopy P)) ∧ b.length = appended P r ∧
  ∃ t ∈ (tallies P)[c]!.tests.val, t.weighed.val < r ∧ ∃ i ∈ Slots.order t, Slots.Multiplies (line P i) ∧ ∃ s ∈ P.steps.val,
    Honest.Repeats (line P i) s ∧ s.kind = .Kept ∧ s.round.val < r ∧ ∃ w ∈ dotWires s, w ∈ givens P ∧ T.values w = .k [1]

end Refine.SeedEngineFirm.Met
