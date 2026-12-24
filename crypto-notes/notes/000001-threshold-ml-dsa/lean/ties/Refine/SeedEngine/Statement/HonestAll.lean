import Refine.SeedEngine.Statement.DealingBuilt
import Refine.SeedEngine.Statement.HonestTable
import Refine.SeedEngine.Statement.LinkRun
import Refine.SeedEngine.Statement.PanelsBuilt
import Refine.SeedEngine.Statement.PlacedBuilt
import Refine.SeedEngine.Statement.PlaceRows
import Refine.SeedEngine.Statement.LevelsModel
import Refine.SeedEngine.Statement.LinkBuilt
import Refine.SeedEngine.Statement.LinkChecked
/-! # The claims on honest steps, in groups -/
namespace Refine.SeedEngine.Batch

/-- Keys, Join, wires, a round and Verdict. -/
def HonestSteps : Prop := Agrees ∧ Notions ∧ JoinPasses ∧ DrawShares ∧ LocalShares ∧ FormShares ∧ PadsCancel ∧ TermsAdd ∧ BundlesOpen ∧
  RoundPasses ∧ VerdictPasses
/-- The check on points and on values, and its levels in the model. -/
def HonestChecks : Prop := Check.BatchTracks ∧ Check.LevelTracks ∧ Check.EndTracks ∧ Check.BlindsSilence ∧ Check.WeighsTrue ∧
  Check.FoldsTrue ∧ Check.OpensTrue ∧ Check.EndsTrue ∧ Check.OneLayout ∧ Check.LevelsModel
/-- The rows and the gap of the link. -/
def HonestLinks : Prop := LinkJoined ∧ LinkChecked ∧ Build.BuiltApart ∧ Build.BuiltLines
/-- A whole batch. -/
def HonestRuns : Prop := RepliesShow ∧ KeepsTable ∧ TableShares ∧ TableExists ∧ PlaceRows ∧ BatchPasses ∧ LinkRuns ∧
  HonestBatch ∧ Build.BuiltPlaced ∧ Build.BuiltPanels ∧ Build.BuiltDealing
/-- The premises of BatchPasses and HonestBatch can be met, on a plan with two rounds, an outsider, no level and no link. -/
def BatchMet : Prop := ∀ aes, ∃ P k T x c z x' m, RunOk P ∧ Placed P ∧ Table.Sound T P ∧ Going aes P k T x c ∧
  (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem ∧
    ∀ y ∈ (z j).link, ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0) ∧
  Sending aes P k (rounds P + 1) c.g z x' m ∧ rounds P = 2 ∧ P.parties.outsiders.val ≠ 0 ∧
  FlowOk P ∧ Panels P ∧ Dealing P ∧ T.Wired P ∧ ClaimsHold P T.mem ∧ P.link = none

end Refine.SeedEngine.Batch
