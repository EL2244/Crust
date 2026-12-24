import Refine.Ogive.Proof.Keygen.Certify
/-! # Key generation -/
namespace Refine.Ogive
open Keygen
theorem keygen_claims [ogive.Ext] {φ : Fns} (C : Computes φ) : KeygenClaims φ (Waits φ) fun x t => IsBoard φ x.run t :=
  ⟨start_spec C, fun _ _ b h => reply_spec C h b, new_relay C, fun _ _ j b h => takes_spec C h j b,
    fun _ _ v h => round_spec C h v, fun _ _ v h => finish_relay C h v⟩
end Refine.Ogive
