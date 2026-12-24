import Refine.SeedEngineFirm.Proof.SearchOwner.Join
import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Yields
import Refine.SeedEngineFirm.Proof.SearchOwner.Wires.Fit
/-! # The search names no honest owner of rows or ties -/
namespace Refine.SeedEngineFirm.Proof
open Dispute.Owner

theorem ownersSpared_holds : Dispute.OwnersSpared := ownersSpared
theorem dealerTrue_holds : Dispute.DealerTrue := dealerTrue
theorem wiresFit_holds : Dispute.WiresFit := Wires.wiresFit
theorem unnamed_holds : Dispute.Unnamed := unnamed Wires.wiresFit fun W A al h _ => Wires.yields W A al h

end Refine.SeedEngineFirm.Proof
