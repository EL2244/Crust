import Refine.SeedEngine.Proof.Images
/-! # Weights in the Galois ring and in its image -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Finset
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem map_unit_inverse {a : R} (h : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) :=
  (inverse_eq (by rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one])).symm
theorem map_weight {x : ℕ → R} {y : ℕ → S} (e : ∀ l, φ (x l) = y l) (a : R) (U j : ℕ) (h : ∀ l ∈ (members U).erase j, IsUnit (x j - x l)) :
    φ (weight x a U j) = weight y (φ a) U j := by
  rw [weight, weight, map_prod]
  exact prod_congr rfl fun l hl => by rw [map_mul, map_unit_inverse φ (h l hl), map_sub, map_sub, e, e]
variable {m n : ℕ} (hm : Degree m) (h : 1 ≤ n)
theorem embedL_point (j : ℕ) : embedL hm h (pointG m n j) = pointZ m n j := embedL_digits hm h _
theorem embedL_slot {t : seed_engine.keys.Terms} (hm : Degree (degreeOf t)) (s : ℕ) : embedL hm h (slotG t n s) = slotZ t n s := by
  rw [slotG, slotZ]
  split
  exacts [map_zero _, embedL_digits hm h _]
/-- The weight of holder j over a panel of holders under k. -/
theorem embedL_weight {U j k : ℕ} (hk : k < 2 ^ m) (hU : U < 2 ^ k) (hj : j < k) (a : GR m n) :
    embedL hm h (weight (pointG m n) a U j) = weight (pointZ m n) (embedL hm h a) U j := by
  refine map_weight _ (embedL_point hm h) a U j fun l hl => unit_inG hm (by omega) ?_ (by have := (mem_erase.1 hl).1; omega)
  have := (mem_members.1 (mem_erase.1 hl).2).2
  by_contra c
  rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
  cases this

end Refine.SeedEngine.Proof
