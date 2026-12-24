import Refine.FrazilRobust.Proof.Ahead.Base
import Refine.FrazilRobust.Proof.Profile
import Refine.FrazilRobust.Proof.Letter
import Refine.FrazilRobust.Proof.Items
import Refine.FrazilRobust.Proof.Draw
import Refine.FrazilRobust.Proof.Commit
import Refine.FrazilRobust.Proof.Audit
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Rebuild
import Refine.FrazilRobust.Proof.Rows
import Refine.FrazilRobust.Proof.Case
import Refine.Frazil.Proof.Sources
import Refine.Frazil.Proof.View
import Refine.SeedEngineFirm.Proof.Rest
import Refine.SeedEngineFirm.Proof.Fit
/-! # The claims on the calls below hold -/
namespace Refine.FrazilRobust.Proof.Ahead
open frazil_robust (Ext)
instance laws [Ext] : Laws := ⟨rows_holds, orders_holds, sources_holds, stocks_holds, draws_holds, sites_holds, centres_holds, commits_holds, adds_holds,
  sets_holds, openings_holds, blends_holds, answers_holds, tests_holds, programs_holds, hearing_holds, describes_holds, nonces_holds, reruns_holds,
  earlyCases_holds, deadCases_holds, holding_holds, readers_holds, SeedEngineFirm.Proof.evenLifts, SeedEngineFirm.Proof.fitCalls_holds,
  Frazil.expands_holds, fun k h => (Frazil.signed_holds.1 k h).1, Frazil.Proof.digests_holds⟩
end Refine.FrazilRobust.Proof.Ahead
