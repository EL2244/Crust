import Refine.NunatakCores.Statement
import Refine.NunatakCores.Proof.Armed
import Refine.NunatakCores.Proof.Batch
import Refine.NunatakCores.Proof.Batch.Parts
import Refine.NunatakCores.Proof.Circuit
import Refine.NunatakCores.Proof.Coordinator.Hosts
import Refine.NunatakCores.Proof.Coordinator.Round
import Refine.NunatakCores.Proof.Cores
import Refine.NunatakCores.Proof.Families
import Refine.NunatakCores.Proof.Honest
import Refine.NunatakCores.Proof.Import
import Refine.NunatakCores.Proof.Joined
import Refine.NunatakCores.Proof.Keygen
import Refine.NunatakCores.Proof.Keygen.Maker
import Refine.NunatakCores.Proof.Keys
import Refine.NunatakCores.Proof.Layout.Passes
import Refine.NunatakCores.Proof.Model
import Refine.NunatakCores.Proof.Parts
import Refine.NunatakCores.Proof.Party
import Refine.NunatakCores.Proof.Rules
import Refine.NunatakCores.Proof.Runs
import Refine.NunatakCores.Proof.Values
/-! # The claims on nunatak-cores -/
namespace Refine.NunatakCores.Main
open Proof Proof.Coord
theorem profiles [nunatak_cores.Ext] : Profiles := ⟨rows_holds, readsProfile_holds, numbers_holds, chains_holds, slots_holds, onRoles_holds, panels_holds,
  modelled_holds, coarseOk_holds, places_holds, lanes_holds, bits_holds, makesCores_holds, sized_spec⟩
theorem stored [nunatak_cores.Ext] : Stored :=
  ⟨onSlots_holds, groups_holds, shares_holds, admitsKeys_holds, records_holds, splits_holds, takesString_holds, rebuilds_holds, offFamilies_holds,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
theorem steps [nunatak_cores.Ext] : Steps := ⟨onLimits_holds, onViews_holds, digests_holds, sends_holds, lengths_holds, checks_holds⟩
theorem memories [nunatak_cores.Ext] : Memories := ⟨orders_holds, pools_holds, whole_holds, counts_holds, knowing_holds⟩
theorem holders [nunatak_cores.Ext] : Holders := ⟨starts_holds, joins_holds, rounds_holds, signing_holds, reports_holds, saltCounts_holds⟩
theorem coordinators [nunatak_cores.Ext] : Coordinators := ⟨founds_holds, coordinates_holds, hosts_holds, verified_holds, fun _ => rfl⟩
theorem rules [nunatak_cores.Ext] : Rules :=
  ⟨spentOnce_holds, leaves_holds, once_holds, Runs.stops_holds, Runs.inOrder_holds, Runs.logged_holds, staysArmed_holds, spendsOnce_holds⟩
theorem fitting : Fitting := ⟨Honest.symmetric_holds, Honest.cancels_holds, Honest.complete_holds, Honest.finding_holds⟩
theorem generates [nunatak_cores.Ext] : Generates :=
  ⟨Keygen.programs_holds, Keygen.starts_holds, Keygen.hosting_holds, Keygen.steps_holds, Keygen.safe_holds,
    Keygen.begins_holds, Keygen.makes_holds⟩
theorem laid [nunatak_cores.Ext] : Laid := ⟨runsCircuits_holds, adding_holds, laysOut_holds, runsParts_holds, Pass.passes_holds⟩
theorem prepared [nunatak_cores.Ext] : Prepared :=
  ⟨Prep.starts_holds, Prep.onWatch_holds, Prep.steps_holds, Prep.safe_holds, Prep.leaves_holds, Prep.transposes_holds, Prep.deals_holds, Prep.places_holds,
    Prep.unseeded_holds⟩
theorem joined [nunatak_cores.Ext] : Joined := Joined.joined_holds
theorem refines : Claim := ⟨profiles, stored, steps, memories, holders, coordinators, rules, fitting, generates, laid, prepared, joined⟩
end Refine.NunatakCores.Main
