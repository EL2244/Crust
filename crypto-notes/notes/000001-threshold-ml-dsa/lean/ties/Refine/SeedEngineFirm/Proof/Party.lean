import Refine.SeedEngineFirm.Proof.Party.Join
import Refine.SeedEngineFirm.Proof.Party.Send
import Refine.SeedEngineFirm.Proof.Calls
import Refine.SeedEngineFirm.Proof.Desk
import Refine.SeedEngineFirm.Proof.Safe
import Refine.SeedEngineFirm.Proof.Pour
import Refine.SeedEngineFirm.Proof.Vectors
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Vectors.Scales
import Refine.SeedEngineFirm.Proof.Vectors.Part
import Refine.SeedEngineFirm.Proof.Plans
import Refine.SeedEngineFirm.Proof.Pads
import Refine.SeedEngineFirm.Proof.Words
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngineFirm.Proof.Slots
import Refine.SeedEngine.Proof.Run
/-! # The claims on parties and on the coordinator of firm batches and runs -/
namespace Refine.SeedEngineFirm.Proof
open Refine.SeedEngine.Batch.Proof (others)

theorem below : Below := ⟨loads_holds, reads_holds, counts_holds, onFirm_holds, factors, scales, parts, vectors, padStreams_holds,
  padUnits_holds, wordCalls_holds, births_holds, commitCalls_holds, entryCalls_holds, wholes_holds, crewed_holds, spreads_holds⟩
theorem startsFirm_holds : StartsFirm := startsFirm below
theorem takesFirm_holds : TakesFirm := takesFirm others below
theorem sendsFirm_holds : SendsFirm := sendsFirm others below
theorem endsFirm_holds : EndsFirm := endsFirm below
theorem safeFirm_holds : SafeFirm := safeFirm startsFirm_holds growsFirm takesFirm_holds sendsFirm_holds endsFirm_holds opening
theorem desksStart_holds : DesksStart := desksStart below
theorem relaysFirm_holds : RelaysFirm := relaysFirm below
theorem desksServe_holds : DesksServe := desksServe below

end Refine.SeedEngineFirm.Proof
