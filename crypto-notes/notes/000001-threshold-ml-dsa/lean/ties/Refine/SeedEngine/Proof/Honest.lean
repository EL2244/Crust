import Refine.SeedEngine.Statement.HonestAll
import Refine.SeedEngine.Proof.Honest.Bundles
import Refine.SeedEngine.Proof.Honest.Check
import Refine.SeedEngine.Proof.Honest.Dealing
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Honest.Forms
import Refine.SeedEngine.Proof.Honest.Join
import Refine.SeedEngine.Proof.Honest.Keeps
import Refine.SeedEngine.Proof.Honest.Keys
import Refine.SeedEngine.Proof.Honest.Levels
import Refine.SeedEngine.Proof.Honest.Link
import Refine.SeedEngine.Proof.Honest.LinkBuilt
import Refine.SeedEngine.Proof.Honest.LinkChecked
import Refine.SeedEngine.Proof.Honest.LinkRunBatch
import Refine.SeedEngine.Proof.Honest.Local
import Refine.SeedEngine.Proof.Honest.Notions
import Refine.SeedEngine.Proof.Honest.Pads
import Refine.SeedEngine.Proof.Honest.Replies
import Refine.SeedEngine.Proof.Honest.Round
import Refine.SeedEngine.Proof.Honest.Table
import Refine.SeedEngine.Proof.Honest.TableExists
import Refine.SeedEngine.Proof.Honest.Panels
import Refine.SeedEngine.Proof.Honest.Placed
import Refine.SeedEngine.Proof.Honest.PlaceRows
import Refine.SeedEngine.Proof.Honest.Terms
import Refine.SeedEngine.Proof.Honest.Verdict
import Refine.SeedEngine.Proof.Honest.Whole
/-! # The claims on honest steps -/
namespace Refine.SeedEngine.Batch.Proof
theorem roundPasses_holds : RoundPasses := Honest.roundPasses_of padsCancel_holds
theorem honestSteps_holds : HonestSteps := ⟨agrees_holds, notions_holds, joinPasses_holds, drawShares_holds, localShares_holds,
  formShares_holds, padsCancel_holds, termsAdd_holds, bundlesOpen_holds, roundPasses_holds, verdictPasses_holds⟩
theorem honestChecks_holds : HonestChecks := ⟨batchTracks_holds, levelTracks_holds, endTracks_holds, blindsSilence_holds, weighsTrue_holds,
  foldsTrue_holds, opensTrue_holds, endsTrue_holds, oneLayout_holds, levelsModel_holds⟩
theorem honestLinks_holds : HonestLinks := ⟨linkJoined_holds, linkChecked_holds, builtApart_holds, builtLines_holds⟩
theorem honestRuns_holds : HonestRuns := ⟨repliesShow_holds, keepsTable_holds, tableShares_holds, tableExists_holds,
  placeRows_holds, batchPasses_holds, linkRuns_holds, honestBatch_holds, builtPlaced_holds,
  builtPanels_holds, builtDealing_holds⟩
end Refine.SeedEngine.Batch.Proof
