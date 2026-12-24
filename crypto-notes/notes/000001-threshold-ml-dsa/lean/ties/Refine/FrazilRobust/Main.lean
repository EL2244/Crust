import Refine.FrazilRobust.Statement
import Refine.FrazilRobust.Proof.Profile
import Refine.FrazilRobust.Proof.Letter
import Refine.FrazilRobust.Proof.Items
import Refine.FrazilRobust.Proof.Holder
import Refine.FrazilRobust.Proof.Story
import Refine.FrazilRobust.Proof.Certificate
import Refine.FrazilRobust.Proof.Draw
import Refine.FrazilRobust.Proof.Commit
import Refine.FrazilRobust.Proof.Audit
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Rebuild
import Refine.FrazilRobust.Proof.Rows
import Refine.FrazilRobust.Proof.Case
import Refine.FrazilRobust.Proof.List
import Refine.FrazilRobust.Proof.Held
import Refine.FrazilRobust.Proof.Ahead
import Refine.FrazilRobust.Proof.Audited
import Refine.FrazilRobust.Proof.Party
import Refine.FrazilRobust.Proof.Watch
import Refine.FrazilRobust.Proof.Books
import Refine.FrazilRobust.Proof.Coordinator
import Refine.FrazilRobust.Proof.Rules
import Refine.FrazilRobust.Proof.Safe
import Refine.FrazilRobust.Proof.Verifies
import Refine.FrazilRobust.Proof.Lives
import Refine.FrazilRobust.Witness.Met
import Refine.FrazilRobust.Witness.Staged
import Refine.FrazilRobust.Witness.Entered
/-! # The theorems on frazil-robust -/
namespace Refine.FrazilRobust.Main
open Proof

section
set_option linter.unusedSectionVars false
variable [frazil_robust.Ext]
theorem forming : Forming :=
  ⟨rows_holds, readers_holds, letters_holds, rereads_holds, orders_holds, sources_holds, stocks_holds, rosters_holds, starts_holds, newHolders_holds⟩
theorem values : Values :=
  ⟨draws_holds, responds_holds, sites_holds, centres_holds, commits_holds, adds_holds, sets_holds, openings_holds, blends_holds, answers_holds, tests_holds, programs_holds, hearing_holds, describes_holds, nonces_holds, cuts_holds⟩
theorem telling : Telling :=
  ⟨tales_holds, cases_holds, tags_holds, opens_holds, prefaces_holds, judges_holds, redraws_holds, forms_holds, reruns_holds, lateCases_holds, earlyCases_holds, deadCases_holds, holding_holds⟩
theorem parties : Parties :=
  ⟨lists_holds, steps_holds, showings_holds, disputes_holds, prepares_holds, audits_holds, starting_holds, answering_holds, timers_holds⟩
theorem coordinators : Coordinators :=
  ⟨watches_holds, newOffice_holds, rounds_holds, officeStarts_holds, tells_holds⟩
theorem returning : Returning :=
  ⟨accepts_holds, partyRuns_holds, coordinatorRuns_holds, startsReturn_holds, entered_holds, lives_holds, tasks_holds⟩
theorem rules : Rules :=
  ⟨keeps_holds, unmarked_holds, repeats_holds, withdrawn_holds, begins_holds, approves_holds, staysHeld_holds, shownOnly_holds, maskedStays_holds, oneUse_holds, verifies_holds⟩
end
theorem modelled : Modelled := ⟨levels_holds, placesJoined_holds, commitJoined_holds, lanesJoined_holds, queueJoined_holds⟩
theorem met : Met := met_holds
theorem staged : Staged := staged_holds
theorem claim : Claim := ⟨met, staged, modelled, ⟨forming, values, telling, parties, coordinators, returning, rules⟩⟩

end Refine.FrazilRobust.Main
