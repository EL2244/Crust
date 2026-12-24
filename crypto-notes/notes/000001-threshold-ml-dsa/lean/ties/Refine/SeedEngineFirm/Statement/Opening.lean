import Refine.SeedEngineFirm.Statement.Run
import Rust.SeedEngineDispute.Funs
/-! # The opening of a batch

The paragraph on opening in section 5 of specs/exact-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- open_batch follows the machine, and starts the search with no question and no work. -/
def Opening : Prop := Words64 → ∀ r x, FirmOk x.plan → Acts r x → run.dead.Run.open_batch r ⦃ o r' =>
  Matches Done o x.openBatch.1 ∧ Acts r' x.openBatch.2 ∧ (o = .Ok () → ∃ d, r'.dead = some d ∧
    firm.dispute.sums.Cache.new r.plan = .ok d.cache ∧ d.k = none ∧ d.f = none ∧ d.p = none ∧ d.l = none) ⦄

end Refine.SeedEngineFirm
