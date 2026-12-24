import Refine.SeedEngine.Proof.Primes.Whole
import Refine.SeedEngine.Proof.Primes.Rows
import Refine.SeedEngine.Proof.Primes.Star
import Refine.SeedEngine.Proof.Primes.Fold
import Refine.SeedEngine.Proof.Primes.Cross
/-! # The check over P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem bigSix_holds : BigSix := fun W => ⟨by simp [prime.Six.Insts.Seed_engineCheckBig.PACK], fun P _ =>
  ⟨fun _ w _ hr hl => ⟨fun products hf hw hu => rows_spec hf hw hu P w products hr hl, fun x y lx ly =>
      ⟨fun e => by show prime.Six.Insts.Seed_engineCheckBig.star _ _ w x y = _; unfold prime.Six.Insts.Seed_engineCheckBig.star; rw [e],
        fun _ ha _ hp hc h1 h2 => ⟨star_spec W w x y hr hl lx ly ha hp hc h1 h2, dot_turned ..⟩⟩⟩,
    fun _ h => ⟨cross_spec h P, fun _ _ => rfl, fun first next x y => fold_spec W h P first next x y⟩⟩⟩

end Refine.SeedEngine.Batch.Words.Primes
