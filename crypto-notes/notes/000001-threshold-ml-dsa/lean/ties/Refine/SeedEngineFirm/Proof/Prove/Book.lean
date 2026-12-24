import Refine.SeedEngineFirm.Proof.Prove.Book.Moves
import Refine.SeedEngineFirm.Proof.Prove.Book.Weigh
/-! # The calls on a book -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)

theorem _root_.Refine.SeedEngineFirm.Proof.books_holds : Books := fun W => ⟨default_spec, fun _ _ h ok => ⟨sizes_spec W h ok, blocks_spec W h ok,
  fun _ _ h' ok' => ⟨like_spec W h ok h' ok', book_add W h ok h' ok'⟩, book_constants W h ok, book_inner W h ok,
  fun inputs _ _ _ _ => book_enter W h ok inputs, book_holds W h ok, fun _ _ _ last _ without _ _ _ => book_weigh W h ok last without⟩⟩

end Refine.SeedEngineFirm.Prove
