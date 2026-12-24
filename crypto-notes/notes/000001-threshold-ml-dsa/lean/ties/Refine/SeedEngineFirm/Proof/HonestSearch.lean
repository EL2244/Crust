import Refine.SeedEngineFirm.Proof.HonestSearch.Faithful
import Refine.SeedEngineFirm.Proof.HonestSearch.Stood
import Refine.SeedEngineFirm.Proof.HonestSearch.Key
import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeOpened
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeLogs
import Refine.SeedEngineFirm.Proof.Party
import Refine.SeedEngineFirm.Proof.HonestSearch.Spared
import Refine.SeedEngineFirm.Proof.HonestSearch.Public
/-! # The premises of the search: `Opened` and `Logs` hold -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
theorem _root_.Refine.SeedEngineFirm.Proof.opened_holds : Opened := SeedEngineFirm.Proof.Bridge.opened
theorem _root_.Refine.SeedEngineFirm.Proof.logs_holds : Logs :=
  SeedEngineFirm.Proof.Bridge.logs_of SeedEngineFirm.Proof.below SeedEngineFirm.Proof.safeFirm_holds

end Refine.SeedEngineFirm.Dispute
