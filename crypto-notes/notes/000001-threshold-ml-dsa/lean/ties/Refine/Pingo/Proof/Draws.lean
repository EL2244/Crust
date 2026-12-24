import Refine.Pingo.Proof.Draws.Fix
import Refine.Pingo.Proof.Draws.Latent
import Refine.Pingo.Proof.Draws.Nonce
/-! # The draws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
theorem asPrinted : AsPrinted := by
  refine ⟨rfl, fun _ => rfl, fun c => ?_, fun _ _ _ _ => rfl⟩
  rw [show (c : ℝ) / 2 ^ 64 + 1 / 2 = ((c + 2 ^ 63 : ℤ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) by push_cast; ring, Int.floor_div_natCast, Int.floor_intCast]; rfl
theorem drawing : Drawing := ⟨asPrinted, sorts, fixes, latents, nonces⟩

end Refine.Pingo
