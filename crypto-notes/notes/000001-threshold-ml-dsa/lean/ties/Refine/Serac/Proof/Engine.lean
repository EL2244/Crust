import Refine.SeedEngine.Proof.Prime
import Rust.Serac.Funs.View
/-! # Two calls that read residues modulo P -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine

theorem takeP_here (W : Words64) (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) : seed_engine.prime.take b count
    ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP count.val (bytes b.val))) ⦄ :=
  ((SeedEngine.Proof.bytesP_holds W).2.1 b count false h).1
theorem first_spec : view.FIRST ⦃ r => r.val = 101 ⦄ := by
  have := SeedEngine.Proof.bytesSix_val
  unfold view.FIRST
  step*

end Refine.Serac.Proof
