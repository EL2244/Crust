import Refine.SeedEngineFirm.Statement.Safe
import Refine.SeedEngineFirm.Statement.Relay
import Refine.SeedEngineFirm.Statement.Crew
import Refine.SeedEngine.Proof.Run.Base
/-! # Firm parties: the claims below, and rules that follow from FirmOk -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

/-- The claims on plans, vectors, pads, words, tallies, crews and claims by slot. -/
structure Below : Prop where
  loads : Loads
  reads : Reads
  counts : Counts
  onFirm : OnFirm
  factors : Factors
  scales : Scales
  parts : Parts
  vectors : Vectors
  streams : PadStreams
  units : PadUnits
  words : WordCalls
  births : Births
  commits : CommitCalls
  entries : EntryCalls
  wholes : Wholes
  crewed : Crewed
  spreads : Spreads

theorem _root_.Refine.SeedEngineFirm.FirmOk.online (h : FirmOk P) (r : P.run = true) : OnlineOk P := by simpa [r] using h.mode
theorem _root_.Refine.SeedEngineFirm.FirmOk.batch (h : FirmOk P) (r : P.run = false) : BatchOk P := by simpa [r] using h.mode
theorem _root_.Refine.SeedEngineFirm.FirmOk.carried (h : FirmOk P) : Carried P := by
  refine ⟨h.toFramed, h.laid, fun s hs n e => ?_, fun p hp b => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
    have k := ((h.places _ hs).2.2.2.1 n e).1
    have o := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have q : step P p = P.steps.val[p] := getElem!_pos P.steps.val p hp
    rw [q, k] at o
    exact o.1.1
  · cases r : P.run
    · exact absurd b ((h.batch r).alone.2.1 p)
    · obtain ⟨-, -, a, -, -, -, -, w, e⟩ := (h.online r).bare p b
      exact ⟨a, by simp [e]⟩
theorem _root_.Refine.SeedEngineFirm.FirmOk.targets (h : FirmOk P) : allTargets P = listed (preparers P) := by
  simp [allTargets, h.senders.2.2.1]

end Refine.SeedEngineFirm.Proof
