import Refine.LargeEngine.Proof.Honest
import Refine.LargeEngine.Proof.Apart
import Refine.LargeEngine.Statement
import Refine.LargeEngine.Proof.Numbers
import Refine.LargeEngine.Proof.Laws
import Refine.LargeEngine.Proof.Lanes
import Refine.LargeEngine.Proof.Planes
import Refine.LargeEngine.Proof.Matrices
import Refine.LargeEngine.Proof.Points
import Refine.LargeEngine.Proof.Huge
import Refine.LargeEngine.Proof.Texts
import Refine.LargeEngine.Proof.Copies
import Refine.LargeEngine.Proof.Pointed
import Refine.LargeEngine.Proof.Traced
import Refine.LargeEngine.Proof.Model
import Refine.LargeEngine.Proof.Program
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Macs
import Refine.LargeEngine.Proof.List
import Refine.LargeEngine.Proof.Setup
import Refine.LargeEngine.Proof.Chose
import Refine.LargeEngine.Proof.Completes
import Refine.LargeEngine.Proof.Computed
import Refine.LargeEngine.Proof.Carried
import Refine.LargeEngine.Proof.Dealing
import Refine.LargeEngine.Proof.Gathered
import Refine.LargeEngine.Proof.Handed
import Refine.LargeEngine.Proof.Listed
import Refine.LargeEngine.Proof.Meeting
import Refine.LargeEngine.Proof.Merged
import Refine.LargeEngine.Proof.Ordered
import Refine.LargeEngine.Proof.Piled
import Refine.LargeEngine.Proof.Pooled
import Refine.LargeEngine.Proof.Supply.Meant
import Refine.LargeEngine.Proof.Supply.Met
import Refine.LargeEngine.Proof.CheckRings
import Refine.LargeEngine.Proof.OnCheck
import Refine.LargeEngine.Proof.Splits
import Refine.LargeEngine.Proof.Folds
import Refine.LargeEngine.Proof.OneLeft
import Refine.LargeEngine.Proof.CanCheck
import Refine.LargeEngine.Proof.Run
import Refine.LargeEngine.Proof.Run.Start
import Refine.LargeEngine.Proof.Run.Owned
import Refine.LargeEngine.Proof.Run.Padded
import Refine.LargeEngine.Proof.Relay.Agree
import Refine.LargeEngine.Proof.Relay
import Refine.LargeEngine.Witness.Run
import Refine.LargeEngine.Witness.Keys
/-! # The theorems on large-engine -/
namespace Refine.LargeEngine.Main
open Proof Build

theorem based : Based := ⟨numbers_holds, lawful_holds, faithful_holds, onPlanes_holds, onMatrices_holds, onTerms_holds, onPoints_holds,
  onHuge_holds, onTexts_holds, copies_holds⟩
theorem ringed : Ringed := ⟨pointed_holds, laned_holds, traced_holds, checkRings_holds, splits_holds, rooted_holds⟩
theorem modelled : Modelled := modelled_holds
theorem building : Building := ⟨calls_holds, refusals_holds, keeps_holds, closes_holds, apart_holds, layouts_holds, reading_holds⟩
theorem keyed : Keyed := ⟨grouped_holds, stored_holds, kept_holds, derives_holds, requests_holds, onMacs_holds, onPads_holds, onLists_holds⟩
theorem setUp : SetUp := ⟨paired_holds, joined3_holds⟩
theorem fitting : Fitting := ⟨macsPass_holds, listPasses_holds, padsCancel_holds, pairsAgree_holds, groupsAgree_holds,
  jointMatched_holds⟩
theorem supplying : Supplying := ⟨⟨weighs_holds, framed_holds, fitted_holds, meeting_holds, completes_holds, informs_holds⟩,
  ⟨pooled_holds, piled_holds, listed_holds, chose_holds, handed_holds, gathered_holds⟩,
  ⟨trios_holds, wedged_holds, unwedged_holds, dealing_holds, merged_holds, Supply.meant_holds⟩, ordered_holds, carried_holds, computed_holds⟩
theorem checking : Checking := ⟨checkLawful_holds, onRings_holds, onSide_holds, onCheck_holds, folds_holds, oneLeft_holds⟩
theorem running : Running := ⟨starts_holds, steps_holds, outputs_holds, owned_holds, padded_holds, relays_holds, agree_holds⟩
theorem canHold : CanHold := ⟨termsMet_holds, termsExist_holds, keysCanHold_holds, setUpsMet_holds, listMet_holds,
  Supply.supplyMet_holds, Sides.canCheck_holds, runCanHold_holds⟩
theorem all : Claim := ⟨based, ringed, modelled, building, keyed, setUp, fitting, supplying, checking, running, canHold⟩

end Refine.LargeEngine.Main
