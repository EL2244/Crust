import Refine.SeedEngineFirm.Proof.Honest.Pair.Join
import Refine.SeedEngineFirm.Proof.Party
/-! # The claims of Statement.HonestDesk -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem entriesOpen : EntriesOpen := Pair.entriesOpen
theorem deskSpares : DeskSpares := Pair.deskSpares below safeFirm_holds
theorem partyFollows : PartyFollows := Pair.partyFollows below safeFirm_holds
theorem joinPasses : JoinPasses := Pair.joinPasses
end Refine.SeedEngineFirm.Proof
