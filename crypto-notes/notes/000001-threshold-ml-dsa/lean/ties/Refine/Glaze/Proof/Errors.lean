import Refine.Glaze.Proof.Errors.Centres
import Refine.Glaze.Proof.Errors.Ranged
/-! # The errors, joined -/
noncomputable section
namespace Refine.Glaze.Errors
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked avg)
open _root_.Glaze.Proof
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)

theorem claim : Claim := ⟨latents, scores, centred, ranged⟩

end Refine.Glaze.Errors
