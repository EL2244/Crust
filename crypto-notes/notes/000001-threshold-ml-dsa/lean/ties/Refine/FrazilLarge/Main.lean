import Refine.FrazilLarge.Statement
import Refine.FrazilLarge.Proof.Profile
import Refine.FrazilLarge.Proof.Keys
import Refine.FrazilLarge.Proof.View
import Refine.FrazilLarge.Proof.Commit
import Refine.FrazilLarge.Proof.Stock
import Refine.FrazilLarge.Proof.List
import Refine.FrazilLarge.Proof.Sums
import Refine.FrazilLarge.Proof.Dealer
import Refine.FrazilLarge.Proof.Batch
import Refine.FrazilLarge.Proof.Party
import Refine.FrazilLarge.Proof.Rules.Closes
import Refine.FrazilLarge.Proof.Coordinator
import Refine.FrazilLarge.Proof.Desk
import Refine.FrazilLarge.Proof.Keygen
import Refine.FrazilLarge.Proof.Joined
import Refine.FrazilLarge.Proof.Model
import Refine.FrazilLarge.Witness.Met
import Refine.LargeEngine.Proof.Laws
import Refine.LargeEngine.Proof.Pointed
import Refine.Frazil.Proof.Tables.Written
import Refine.Frazil.Proof.Tables.Laws
/-! # The theorems on frazil-large -/
namespace Refine.FrazilLarge.Main

theorem profiled : Profiled := ⟨rows_holds, parts_holds, sets_holds, bodies_holds, groups_holds, shares_holds⟩
theorem valued : Valued := ⟨digests_holds, weights_holds, points_holds, noise_holds, items_holds, stocks_holds, turns_holds, entries_holds⟩
theorem keyed : Keyed := ⟨deals_holds, receives_holds, Generation.programs_holds, Generation.starts_holds, Generation.batches_holds,
  Generation.lists_holds, Generation.ends_holds, Generation.hosts_holds⟩
theorem prepared : Prepared := ⟨Script.parts_holds, Script.layouts_holds, Script.reads_holds, Script.batches_holds⟩
section
set_option linter.unusedSectionVars false
variable [frazil.Ext]
theorem listing : Listing := ⟨picks_holds, commits_holds, sums_holds, signers_holds, starts_holds, numbers_holds, releases_holds⟩
theorem holding : Holding := ⟨Holder.starts_holds, Holder.joins_holds, Holder.rounds_holds, Holder.takes_holds, Holder.signing_holds,
  Holder.lives_holds⟩
theorem leading : Leading := ⟨Desk.fields_holds, Desk.batches_holds, Desk.drops_holds, Desk.signing_holds⟩
theorem returning : Returning := ⟨Joined.plans_holds, Joined.accepts_holds, Joined.holders_holds, Joined.desks_holds, Joined.makers_holds⟩
end
theorem ruled : Ruled := ⟨Holder.oneUse_holds, Holder.final_holds, Holder.erased_holds, Holder.closes_holds, Holder.overlaps_holds,
  Holder.approves_holds, Holder.tested_holds,   Desk.pairs_holds, Desk.verifies_holds⟩
theorem modelled : Modelled := ⟨Model.numbers_holds, Model.commits_holds, Model.masked_holds, Model.terms_holds, Model.keys_holds, Model.rowed_holds⟩
theorem below : Below := ⟨LargeEngine.Proof.lawful_holds, LargeEngine.Proof.pointed_holds, LargeEngine.Proof.laned_holds,
  Frazil.Tables.Proof.laws_holds, Frazil.Tables.Proof.written_holds⟩
theorem canHold : CanHold := ⟨keysMet_holds, holderMet_holds, deskMet_holds, releaseMet_holds, kitsMet_holds, finishMet_holds,
  logMet_holds, testsMet_holds⟩
theorem claim : Claim := ⟨profiled, valued, keyed, prepared, ⟨listing, holding, leading, returning⟩, ruled, modelled, below, canHold⟩

end Refine.FrazilLarge.Main
