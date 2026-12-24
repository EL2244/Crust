import Refine.OutsideTables.Statement
import Refine.OutsideTables.Proof.Profile
import Refine.OutsideTables.Proof.Pairs
import Refine.OutsideTables.Proof.Keys
import Refine.OutsideTables.Proof.Values
import Refine.OutsideTables.Proof.Forms
import Refine.OutsideTables.Proof.Shares
import Refine.OutsideTables.Proof.Hand
import Refine.OutsideTables.Proof.Sums
import Refine.OutsideTables.Proof.Draw
import Refine.OutsideTables.Proof.Batch
import Refine.OutsideTables.Proof.Helper
import Refine.OutsideTables.Proof.List
import Refine.OutsideTables.Proof.Signer
import Refine.OutsideTables.Proof.Rules
import Refine.OutsideTables.Proof.Rules.Binds
import Refine.OutsideTables.Proof.Coordinator
import Refine.OutsideTables.Proof.Joined.Flows
import Refine.OutsideTables.Proof.Joined.Keygen
import Refine.OutsideTables.Proof.Joined.Coordinator
import Refine.OutsideTables.Proof.Joined.Ends
import Refine.OutsideTables.Proof.Fitting
import Refine.OutsideTables.Proof.Honest
import Refine.OutsideTables.Proof.Model
import Refine.OutsideTables.Witness.Keys
import Refine.OutsideTables.Witness.Batch
import Refine.OutsideTables.Witness.Signer
import Refine.OutsideTables.Witness.Desk
/-! # The theorems on outside-tables -/
namespace Refine.OutsideTables.Main
open Proof

section
set_option linter.unusedSectionVars false
theorem profiled : Profiled := ⟨rows_holds, numbers_holds, orders_holds, stored_holds, paired_holds⟩
theorem valued : Valued := ⟨vectors_holds, streams_holds, oracles_holds, weights_holds, forms_holds, digests_holds, packs_holds⟩
variable [outside_tables.Ext]
theorem keyring : Keyring := ⟨recorded_holds, shared_holds, named_holds, generates_holds, hosts_holds⟩
theorem prepared : Prepared := ⟨draws_holds, starts_holds, steps_holds, finishes_holds⟩
theorem helping : Helping := ⟨expands_holds, hands_holds, adds_holds, helperStarts_holds, helperJoins_holds, helperHands_holds⟩
theorem signing : Signing := ⟨listSteps_holds, signerStarts_holds, signerTakes_holds, signs_holds, signerEnds_holds⟩
theorem leading : Leading := ⟨fields_holds, batches_holds, lists_holds⟩
theorem returning : Returning := ⟨flows_holds, runsOn_holds, leadsOn_holds, makesOn_holds, ends_holds⟩
end
theorem ruled : Ruled := ⟨oneUse_holds, binds_holds, names_holds, approves_holds, verifies_holds⟩
theorem fitting : Fitting := ⟨field4_holds, agreed_holds, rowsFit_holds, padsCancel_holds, formsFit_holds, enrolFit_holds, handFit_holds⟩
theorem modelled : Modelled := ⟨weighs_holds, terms_holds, rowed_holds⟩
theorem canHold : CanHold := ⟨keysMet_holds, crewMet_holds, ⟨batchMet_holds, signerMet_holds, deskMet_holds⟩⟩
theorem claim : Claim :=
  ⟨⟨profiled, valued, keyring, prepared, helping, signing, leading, returning⟩, ruled, fitting, modelled, canHold⟩

end Refine.OutsideTables.Main
