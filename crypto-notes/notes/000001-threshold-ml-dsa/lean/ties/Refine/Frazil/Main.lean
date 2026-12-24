import Refine.Frazil.Statement
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Chained.Batches
import Refine.Frazil.Proof.Chained.Keeps
import Refine.Frazil.Proof.Chained.Keygens
import Refine.Frazil.Proof.Commit
import Refine.Frazil.Proof.Coordinator
import Refine.Frazil.Proof.Draw
import Refine.Frazil.Proof.Ends
import Refine.Frazil.Proof.Fit
import Refine.Frazil.Proof.Fit.Owed
import Refine.Frazil.Proof.Garble
import Refine.Frazil.Proof.Gates
import Refine.Frazil.Proof.Honest
import Refine.Frazil.Proof.Honest.Gather
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
import Refine.Frazil.Proof.Keygen
import Refine.Frazil.Proof.Keygen.Decides
import Refine.Frazil.Proof.Keygen.Sealed
import Refine.Frazil.Proof.Keys
import Refine.Frazil.Proof.List
import Refine.Frazil.Proof.List.Rests
import Refine.Frazil.Proof.Moved
import Refine.Frazil.Proof.Options
import Refine.Frazil.Proof.Party
import Refine.Frazil.Proof.Party.Bound
import Refine.Frazil.Proof.Profile
import Refine.Frazil.Proof.Profile.Levels
import Refine.Frazil.Proof.Profile.Options
import Refine.Frazil.Proof.Ready
import Refine.Frazil.Proof.Second
import Refine.Frazil.Proof.SecondDraw
import Refine.Frazil.Proof.Small
import Refine.Frazil.Proof.Sources
import Refine.Frazil.Proof.Stock
import Refine.Frazil.Proof.Tables.Levers
import Refine.Frazil.Proof.View
import Refine.Frazil.Witness.Coordinator
import Refine.Frazil.Witness.Folds
import Refine.Frazil.Witness.Held
import Refine.Frazil.Witness.Honest
import Refine.Frazil.Witness.Joined
import Refine.Frazil.Witness.Keygen
import Refine.Frazil.Witness.Options
import Refine.Frazil.Witness.Options.Steps
import Refine.Frazil.Witness.Party
import Refine.Frazil.Witness.Round
import Refine.Frazil.Witness.Step
import Refine.Frazil.Witness.Through
/-! # The claims on frazil -/
namespace Refine.Frazil.Main
open Proof
theorem stored [frazil.Ext] : Stored := ⟨rows_holds, options_holds, numbers_holds, arcs_holds, orders_holds, groups_holds, shares_holds, reports_holds, families_holds, circles_holds, unnamed_holds⟩
theorem sourced [frazil.Ext] : Sourced :=
  ⟨positions_holds, signed_holds, weights_holds, spares_holds, expands_holds, moduli_holds, ringWeights_holds, draws_holds,
    drawsSigned_holds, moves_holds, Second.moveMasks_holds, Second.moveSums_holds, Second.verdictMasks_holds⟩
theorem prepared [frazil.Ext] : Prepared := ⟨Tables.Proof.scripts_holds, Tables.Proof.digits_holds, Tables.Proof.values_holds, Tables.Proof.atBuilder_holds, Tables.Proof.factors_holds,
  Tables.Proof.leverScripts_holds, Tables.Proof.leverValues_holds, Tables.Proof.deeperLaws_holds, Tables.Proof.signs_holds, Batch.Proof.layouts_holds, Batch.layoutsOn_holds, Batch.plansOn_holds, Batch.offTable_holds,
  Batch.Proof.starts_holds, Batch.Proof.steps_holds, Batch.Proof.forms_holds, Batch.Proof.finishes_holds⟩
theorem generates [frazil.Ext] : Generates := ⟨Keygen.Proof.roots_holds, Keygen.Proof.trees_holds, Keygen.Proof.lists_holds, Keygen.Proof.starts_holds, Keygen.Proof.steps_holds,
  Keygen.Proof.finishes_holds, Keygen.Proof.hosts_holds, Keygen.Proof.startsOn_holds, Keygen.Proof.startsSealed_holds, Keygen.Proof.laterOn_holds⟩
theorem moving [frazil.Ext] : Moving := ⟨Second.Proof.stores_holds, Second.Proof.serve_holds, Second.Proof.meets_holds, Second.Proof.enters_holds, Second.Proof.starts_holds,
  Second.Proof.draws_holds, Second.Proof.steps_holds, Second.Proof.finishes_holds, Second.Proof.hosts_holds⟩
theorem linked [frazil.Ext] : Linked := ⟨Chained.counts_holds, Chained.keeps_holds, Chained.batches_holds, Chained.keygens_holds⟩
theorem committing [frazil.Ext] : Committing := ⟨commits_holds, sums_holds, residues_holds, vectors_holds, walks_holds, garbles_holds, answers_holds,
  opens_holds, walkFinds_holds, seedsOpen_holds, rowsOpen_holds⟩
theorem listing [frazil.Ext] : Listing := ⟨digests_holds, picks_holds, signers_holds, starts_holds, steps_holds, keeps_holds, waits_holds, Holder.unmoved_holds, rests_holds⟩
theorem holders [frazil.Ext] : Holders :=
  ⟨stocks_holds, Holder.starts_holds, Holder.joins_holds, Holder.rounds_holds, Holder.takes_holds, Holder.signing_holds, Holder.showing_holds,
    Holder.late_holds⟩
theorem rules [frazil.Ext] : Rules := ⟨Holder.rules_holds, Holder.spends_holds, Holder.singles_holds, Holder.final_holds, Holder.withheld_holds, Holder.declines_holds, Holder.bound_holds, Holder.hedged_holds, Holder.distinct_holds⟩
theorem coordinators [frazil.Ext] : Coordinators :=
  ⟨Desk.Proof.entries_holds, Desk.Proof.fields_holds, Desk.Proof.enters_holds, Desk.Proof.offTable_holds, Desk.Proof.batches_holds, Desk.Proof.lists_holds, Desk.Proof.verifies_holds,
    Desk.Proof.keeps_holds⟩
theorem returning [frazil.Ext] : Returning := Joined.all Joined.engine
theorem fitting [frazil.Ext] : Fitting := ⟨Honest.forms_holds, Honest.formsOn_holds, Honest.moves_holds, Honest.coins_holds, Honest.numbers_holds, Honest.bodies_holds,
  Honest.commits_holds, Honest.shown_holds, Honest.walks_holds, Honest.madeShared_holds, Honest.liftsShared_holds,
  Honest.giftsShared_holds, Honest.oneNonce_holds, Honest.places_holds⟩
theorem keying : Keying := ⟨Honest.deals_holds, Honest.mirrors_holds, Honest.keyValues_holds,
  Honest.passes_holds, Honest.keyHeld_holds⟩
theorem reading : Reading :=
  ⟨Fit.requests_holds, Fit.commitments_holds, Fit.lists_holds, Fit.entries_holds, Fit.answers_holds, Fit.ends_holds, Fit.owes_holds,
    Fit.settles_holds⟩
theorem running : Running := ⟨Honest.gathers_holds, Honest.supplies_holds, Honest.resumes_holds, Honest.begins_holds, Honest.unheld_holds, Honest.rounds_holds, Honest.assembles_holds⟩
theorem optional : Optional := ⟨Honest.tags_holds, Honest.opens_holds, Honest.cuts_holds, Honest.levered_holds⟩
theorem modelled [frazil.Ext] : Modelled := ⟨levels_holds, Tables.Proof.written_holds, Tables.Proof.laws_holds, Tables.Proof.joined_holds, scalings_holds, chainsJoined_holds,
  pickJoined_holds, listJoined_holds, walkJoined_holds, Batch.Proof.values_holds, Keygen.Proof.digits_holds, Keygen.Proof.compares_holds,
  Keygen.Proof.decides_holds⟩
theorem canHold : CanHold := ⟨Witness.aligned_met, rowsMet_holds, Honest.Witness.optionsMet_holds, Honest.Witness.stepsMet_holds, ends_holds, Witness.met_holds, Witness.waited_holds, Witness.heldBack_holds, Witness.through_holds, Witness.stepMet_holds, Desk.Witness.met_holds, Witness.runMet_holds, fun W _ => Witness.team_met W,
  ⟨Batch.Witness.met_holds, Keygen.Witness.met_holds, Joined.Witness.entered_holds⟩⟩
theorem refines : Claim :=
  ⟨canHold, stored, sourced, prepared, generates, moving, linked, committing, listing, holders, rules, coordinators, returning, fitting, keying, reading, running, optional, modelled⟩
end Refine.Frazil.Main
