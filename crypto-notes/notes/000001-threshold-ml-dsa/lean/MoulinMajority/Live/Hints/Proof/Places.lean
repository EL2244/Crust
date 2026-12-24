import MoulinMajority.Live.Hints.Plan
import Common.Tools.Ring
/-! # The places at an offset are those of the commitment, shifted -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games

theorem res_add (x y : ZMod (2 ^ 14)) : res (x + y) = res x + (y.val : ℕ) := by
  unfold res
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add]
  generalize x.val = a, y.val = b
  omega
theorem image_nonce (A : Mat) (k : Pair) (c : Fin 256 → ℤ) (z : Pair) :
    A.app (nonceOf k c z).1 + (nonceOf k c z).2 = Common.image A z + -scale c (Common.image A k) := by
  rw [nonceOf, Common.image, Common.image, Common.app_sub, Common.app_scale, Common.scale_add]
  generalize A.app (modq z.1) = a, scale c (A.app (modq k.1)) = b, modq z.2 = d, scale c (modq k.2) = e
  rw [sub_add_sub_comm, sub_eq_add_neg]
theorem placesEq : PlacesEq := fun A k c z n i => by
  unfold places digitsOf moved step
  rw [image_nonce, add_assoc, Pi.add_apply, res_add, Pi.add_apply]
end MoulinMajority.Live.Hints
