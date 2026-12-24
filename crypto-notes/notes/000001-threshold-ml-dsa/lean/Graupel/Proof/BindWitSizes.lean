import Graupel.Proof.BindFrame
import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range

theorem sum_zeta {z : RingOk} {n g : ℕ} (hz : IsPrimitiveRoot z (n + 1)) (hn : 0 < n)
    (h : (univ.image fun k : Fin n => g ^ k.val % (n + 1)) = (range (n + 1)).erase 0)
    (hg : Function.Injective fun k : Fin n => g ^ k.val % (n + 1)) : ∑ k : Fin n, z ^ g ^ k.val = -1 := by
  have hs := hz.geom_sum_eq_zero (by omega)
  rw [← add_sum_erase _ _ (mem_range.2 (Nat.succ_pos n)), ← h, sum_image fun _ _ _ _ e => hg e, pow_zero] at hs
  rw [← eq_neg_of_add_eq_zero_right hs]
  exact sum_congr rfl fun k _ => pow_mod_of_pow_eq_one hz.pow_eq_one _
def ones : Coefficients := fun k => if k.val % 256 = 0 then 1 else 0
theorem ones_place (a : Fin 6) (b : Fin 10) (i : Fin 256) : ones (RingOk.place ((a, b), i)) = if i = 0 then 1 else 0 := by
  have := i.isLt
  rw [ones, RingOk.place_val, show (i.val + 256 * (b.val + 10 * a.val)) % 256 = i by omega]
  simp only [Fin.val_eq_zero_iff]
theorem elt_ones : RingOk.element ones = 1 := by
  rw [RingOk.element, ← RingOk.place.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ones_place, RingOk.basis_place, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero,
    one_mul]
  rw [← sum_mul_sum, sum_zeta (n := 6) RingOk.zeta7_prim (by norm_num) (by decide) (by decide),
    sum_zeta (n := 10) RingOk.zeta11_prim (by norm_num) (by decide) (by decide), neg_mul_neg, one_mul]
theorem norm_ones : norm ones ^ 2 = 60 := by
  rw [norm_sq, ← RingOk.place.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [ones_place]
  norm_num

end Graupel.Proof.Bind
