import Refine.SeedEngine.Statement.Batch
import Refine.SeedEngine.Proof.Apart
import Refine.SeedEngine.Proof.Bundle
import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Proof.Check.Spread
import Refine.SeedEngine.Proof.CheckWide
import Refine.SeedEngine.Proof.Draw
import Refine.SeedEngine.Proof.Draw.OnFamily
import Refine.SeedEngine.Proof.Guarded
import Refine.SeedEngine.Proof.Honest
import Refine.SeedEngine.Proof.Honest.Link
import Refine.SeedEngine.Proof.Honest.Verdict
import Refine.SeedEngine.Proof.HonestSealed
import Refine.SeedEngine.Proof.HonestWide
import Refine.SeedEngine.Proof.LargeTerms.Term
import Refine.SeedEngine.Proof.Link
import Refine.SeedEngine.Proof.OnSlots
import Refine.SeedEngine.Proof.OnSlots.Built
import Refine.SeedEngine.Proof.OnSlots.Chain
import Refine.SeedEngine.Proof.Parts
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Plan.Getters
import Refine.SeedEngine.Proof.Plan.Seals
import Refine.SeedEngine.Proof.Program
import Refine.SeedEngine.Proof.Program.Apart
import Refine.SeedEngine.Proof.Program.Spread
import Refine.SeedEngine.Proof.Reaches
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.Relay.PartsChain
import Refine.SeedEngine.Proof.Relay.Unsealing
import Refine.SeedEngine.Proof.Ring
import Refine.SeedEngine.Proof.Run
import Refine.SeedEngine.Proof.Run.Parts
import Refine.SeedEngine.Proof.Safe
import Refine.SeedEngine.Proof.Terms
import Refine.SeedEngine.Witness.HonestRun
import Refine.SeedEngine.Witness.HonestSealed
import Refine.SeedEngine.Witness.Large
import Refine.SeedEngine.Witness.OnSlots
import Refine.SeedEngine.Witness.Parted
import Refine.SeedEngine.Witness.Run
import Refine.SeedEngine.Witness.Sealed
import Refine.SeedEngine.Witness.Slots
import Refine.SeedEngine.Witness.Spread
import Refine.SeedEngine.Witness.Spreading
/-! # The claims on batches -/
namespace Refine.SeedEngine.Batch
open Proof
theorem piecesHold : Pieces := ⟨getters_holds, sizes_holds, ties_holds, draws_holds, decodes_holds, exact_holds, forms_holds, weighs_holds,
  weighed_holds, weighedWide_holds, weighedLarge_holds, weighedParts_holds, lists_holds, blinds_holds, padsParts_holds, putsParts_holds, covers_holds, cuts_holds, helps_holds, lastReads_holds, sealSizes_holds⟩
theorem sources : Sources := ⟨SeedEngine.Proof.keysServe_holds, servesKeys_holds, Guarded.onlyServed_holds, drawsAll_holds, drawsAmong_holds, drawsOutside_holds, pointed_holds, pointedOn_holds⟩
theorem bundlesHold : Bundles := ⟨slotsJoined_holds, slotsShort_holds, coversJoined_holds, coversJoinedOn_holds, sendsBundles_holds, opens_holds⟩
theorem relaying : Relaying := ⟨relays_holds, oneChain_holds, sizesParts_holds, relaysParts_holds, oneChainParts_holds,
  Witness.partedMet_holds, Relay.unseals_holds, Witness.sealedMet_holds⟩
theorem checks : Checks := ⟨checked_holds, Polys.Ring.ringChecked_holds, layouts_holds, weighsRows_holds, ends_holds, checkedOn_holds,
  Check.Slots.Proof.spread_holds, Check.Slots.Proof.weighs_holds, Check.Slots.Witness.met_holds⟩
theorem links : Links :=
  ⟨linkStarts_holds, linkWeighs_holds, linkSums_holds, linkSlack_holds, linkProves_holds, linkRows_holds, linkGaps_holds,
    linkModel_holds, linkHonest_holds⟩
theorem targetsHold : Targets := ⟨joins_holds, takesReplies_holds, chainsEntries_holds, sendsMessages_holds, finishes_holds,
  takesGifts_holds, tells_holds, safe_holds⟩
theorem spreading : Spreading := ⟨Parts.takesParts_holds, OnSlots.readsParts_holds, Slots.Proof.addsAt_holds, Slots.Proof.handsIn_holds,
  Slots.Proof.blinds_holds, Slots.Proof.onClaims_of Check.Slots.Proof.spread_holds, Slots.Proof.divides_holds, Witness.slotsMet_holds,
  OnSlots.Proof.pairs_holds, OnSlots.Proof.widens_holds, OnSlots.Proof.built_holds, OnSlots.Proof.steps_holds, OnSlots.Proof.stops_holds,
  OnSlots.Proof.serves_holds, OnSlots.Proof.safe_holds, Witness.onSlotsMet_holds⟩
theorem builds : Builds := ⟨Build.calls_holds, Build.grows_holds, Build.closes_holds, Build.apart_holds, Build.guards_holds, Build.packs_holds⟩
theorem spreads : Spreads := ⟨Spread.calls_holds, Spread.finishes_holds, Spread.agrees_holds, Spread.rules_holds, Guarded.fitsSlots_holds,
  Build.Wide.Spreading.met⟩
theorem passing : Passing := ⟨honestSteps_holds, honestChecks_holds, honestLinks_holds, honestRuns_holds, honestWide_holds, padsWide_holds, checksWide_holds⟩
theorem keptApart : KeptApart := ⟨laidApart_holds, oneBlind_holds, builtPasses_of laidApart_holds⟩
theorem reaching : Reaching := ⟨sendPrepared_holds, sendReaches_holds, codePasses_holds⟩
theorem refusing : Refusing := ⟨joinRefuses_holds, finishRefuses_holds⟩
theorem batchCanHold : BatchCanHold := ⟨Witness.batchMet_holds, ⟨Build.Wide.wide_passes, Build.Wide.large_passes, Build.Wide.slots_pass, Build.Wide.outside_passes⟩, fun aes => ⟨Witness.aligned aes, by
  obtain ⟨x, h, e, -, s⟩ := Witness.reached (aes := aes) Witness.adder (by simp [Witness.plans]) 0 (by decide +kernel)
  exact ⟨x, h, s, by rw [e]; decide +kernel⟩⟩⟩
theorem passingSealed : HonestSealed := honestSealed_holds
theorem sealedCanHold : SealedRunMet := Witness.sealedRunMet_holds
theorem refines : Claim :=
  ⟨piecesHold, sources, bundlesHold, relaying, checks, links, targetsHold, spreading, builds, spreads, passing, keptApart, reaching, refusing, batchCanHold,
    passingSealed, sealedCanHold⟩
end Refine.SeedEngine.Batch
