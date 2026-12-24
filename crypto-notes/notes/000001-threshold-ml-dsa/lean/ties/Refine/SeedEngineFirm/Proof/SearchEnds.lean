import Refine.SeedEngineFirm.Proof.SearchEnds.Take
import Refine.SeedEngineFirm.Proof.Dispute
/-! # The search does not stall -/
namespace Refine.SeedEngineFirm.Proof
open Dispute

theorem searchEnds_holds : SearchEnds := fun W =>
  ⟨Ends.ends_on W fun _ _ h _ => lawsK W h.valid, Ends.ends_on W fun _ _ h _ => lawsF W h.valid, Ends.ends_on W fun _ _ h _ => lawsP W h.valid,
    Ends.ends_on W fun _ _ h t => lawsL W h.valid (h.test t)⟩

end Refine.SeedEngineFirm.Proof
