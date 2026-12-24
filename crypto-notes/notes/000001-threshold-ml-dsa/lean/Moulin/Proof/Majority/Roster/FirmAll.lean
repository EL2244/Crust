import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Roster.FirmBack
import Moulin.Proof.Majority.Roster.FirmLift
import Moulin.Proof.Majority.Roster.FirmLow
import Moulin.Proof.Majority.Roster.FirmScribeIdeal
import Moulin.Proof.Signer.U.All
import Moulin.Proof.Signer.U.GBoundAll
import Moulin.Proof.Signer.U.GClashTop
namespace Moulin.Proof.Taken.Firm
open Moulin.Engine.Maj
open Common.Hop (tools)
theorem firms : Firms := ⟨lifted, carried, boxed_holds, backed, FirmUp.simulated, FirmUp.clash_of tools, Firm.bound_holds⟩
end Moulin.Proof.Taken.Firm
