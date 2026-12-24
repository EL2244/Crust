import Refine.SeedEngineFirm.Proof.Claiming.Calls
import Refine.SeedEngineFirm.Proof.Dispute
import Refine.SeedEngineFirm.Proof.Replay
import Refine.SeedEngineFirm.Proof.Spot
import Refine.SeedEngineFirm.Proof.Claims
import Refine.SeedEngineFirm.Proof.Plans
import Refine.SeedEngineFirm.Proof.Vectors
import Refine.SeedEngineFirm.Proof.Pads
import Refine.SeedEngineFirm.Proof.Words
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngine.Proof.Run
/-! # The calls of run/dead.rs -/
namespace Refine.SeedEngineFirm.Proof

theorem needs : Dispute.Needs := ⟨SeedEngine.Batch.Proof.others, ⟨loads_holds, reads_holds, counts_holds, onFirm_holds, factors, scales, parts, vectors,
  padStreams_holds, padUnits_holds, wordCalls_holds, births_holds, commitCalls_holds, entryCalls_holds, wholes_holds, crewed_holds, spreads_holds⟩,
  responds_holds, replays_holds, spots_holds, signers_holds⟩
theorem claiming_holds : Dispute.Claiming := Dispute.claiming needs
theorem basics_holds : Dispute.Basics := Dispute.basics needs

end Refine.SeedEngineFirm.Proof
