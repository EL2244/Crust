import SpongeKem.Route
import Adaptive.Num
import Model.AG.Upper
/-! The small terms. -/
namespace Threshold.Moulin.Ora
open Skel E2E.RO E2E.AX

theorem sq_nn (n : Nat) : (0 : Rat) ≤ (n : Rat) ^ 2 / 2 ^ 512 := div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))
theorem meets_nn (k n : Nat) : 0 ≤ meets k n :=
  Rat.add_nonneg (div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (sq_nn n)
theorem meets_le (k : Nat) {n q : Nat} (h : n ≤ q) : meets k n + 1 / 2 ^ 279 ≤ Perm.meet k q := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h1 : (n : Rat) ≤ q := Rat.natCast_le_natCast.2 h
  have d : ∀ {x y : Rat} (e : Nat), x ≤ y → x / 2 ^ e ≤ y / 2 ^ e := fun e l => by
    rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right l (inv_nonneg' (Rat.pow_nonneg (by decide)))
  exact Rat.add_le_add_right.2 (Rat.le_trans (Rat.add_le_add_right.2 (d _ (Rat.mul_le_mul_of_nonneg_left h1 (z k))))
    (Rat.add_le_add_left.2 (d _ (pow_le_pow_left (z n) h1 2))))
theorem bytes_nn (x e : Nat) : (0 : Rat) ≤ 1 / 2 ^ 278 + (x : Rat) / 2 ^ e :=
  Rat.add_nonneg (by decide +kernel) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))
theorem roLoss_nn {γ : Rat} (h : 0 ≤ γ) (c : Caps2) (r m a : Nat) : 0 ≤ roLoss c γ r m a := Rat.add_nonneg (δDraw_nonneg h ..) (δBox_nonneg h ..)
theorem roLossA_nn {γ : Rat} (h : 0 ≤ γ) (c : Caps2) (r m : Nat) : 0 ≤ roLossA c γ r m := Rat.add_nonneg (E2E.AG.δAlias_nonneg h ..) (δBox_nonneg h ..)
/-- The factor of the byte layer and the sum of all terms. -/
theorem arT {S F X I L P c a x y r D M e : Rat} (t1 : S ≤ F * X + x + y) (f : F ≤ 21 / 20) (x0 : 0 ≤ X) (b0 : 0 ≤ x + y)
    (h : X ≤ I + P + c + a + e) (i : I ≤ L + r) (d : r + c + (x + y) ≤ D) (m : a ≤ M) : S ≤ 21 / 20 * (L + P + D + M + e) := by
  have := Rat.mul_le_mul_of_nonneg_right f x0
  grind
theorem arS {g v s s' x r : Rat} (hg : 0 ≤ g) (l : s ≤ s') (h : x ≤ g * (v + s) + r) : x ≤ g * (v + s') + r := by
  have := Rat.mul_le_mul_of_nonneg_left l hg
  grind
end Threshold.Moulin.Ora
