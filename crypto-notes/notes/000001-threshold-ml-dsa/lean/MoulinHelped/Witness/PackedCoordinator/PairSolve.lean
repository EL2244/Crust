import MoulinHelped.Witness.PackedCoordinator.Nine
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset MoulinHelped Moulin.Proof

def seat7 : Party nine := ⟨7, by decide⟩
def seat8 : Party nine := ⟨8, by decide⟩

theorem weight_fst {ι : Type} (x : ι → ℕ) (s : Finset ι) (a : ι) (e : ℕ) :
    (weight x s a e).1 = (∏ b ∈ s.erase a, ((e : Fp) - x b)) * (∏ b ∈ s.erase a, ((x a : Fp) - x b))⁻¹ := by
  simp only [weight, Prod.fst_prod, Prod.fst_mul, Prod.fst_inv, Prod.fst_sub, Prod.fst_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

abbrev eraseC (a : Party nine) : Finset (Party nine) := @Finset.erase _ (instDecidableEqFin _) univ a

theorem erase_eq (a : Party nine) : @Finset.erase _ (fun a b => propDecidable (a = b)) univ a = eraseC a := by
  unfold eraseC; congr; exact Subsingleton.elim _ _

theorem nine_point (j : Party nine) : nine.point j = j.val + 1 := by simp [nine]

theorem weight_int (a : Party nine) (e : ℕ) : (weight nine.point univ a e).1 =
    ((∏ b ∈ eraseC a, ((e : ℤ) - (b.val + 1 : ℕ)) : ℤ) : Fp) *
      ((∏ b ∈ eraseC a, (((a.val + 1 : ℕ) : ℤ) - (b.val + 1 : ℕ)) : ℤ) : Fp)⁻¹ := by
  rw [weight_fst, erase_eq]; simp only [nine_point]; push_cast; rfl

theorem int_ne {z : ℤ} (h : ¬ (16476570255361 : ℤ) ∣ z) : (z : Fp) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h

def wt (a : Party nine) (s : ℕ) : Fp := (weight nine.point univ a (slotAt s)).1
def det : Fp := wt seat7 0 * wt seat8 1 - wt seat8 0 * wt seat7 1

theorem det_ne : det ≠ 0 := by
  unfold det wt
  rw [show slotAt 0 = 0 from rfl, show slotAt 1 = 129 from rfl, weight_int, weight_int, weight_int, weight_int]
  have e1 : ∏ b ∈ eraseC seat7, ((0 : ℕ) - (b.val + 1 : ℕ) : ℤ) = 45360 := by decide
  have e2 : ∏ b ∈ eraseC seat8, ((129 : ℕ) - (b.val + 1 : ℕ) : ℤ) = 128 * 127 * 126 * 125 * 124 * 123 * 122 * 121 := by decide
  have e3 : ∏ b ∈ eraseC seat8, ((0 : ℕ) - (b.val + 1 : ℕ) : ℤ) = 40320 := by decide
  have e4 : ∏ b ∈ eraseC seat7, ((129 : ℕ) - (b.val + 1 : ℕ) : ℤ) = 128 * 127 * 126 * 125 * 124 * 123 * 122 * 120 := by decide
  have d7 : ∏ b ∈ eraseC seat7, (((seat7.val + 1 : ℕ) : ℤ) - (b.val + 1 : ℕ)) = -5040 := by decide
  have d8 : ∏ b ∈ eraseC seat8, (((seat8.val + 1 : ℕ) : ℤ) - (b.val + 1 : ℕ)) = 40320 := by decide
  rw [e1, e2, e3, e4, d7, d8]
  have hB : ((-5040 : ℤ) : Fp) ≠ 0 := int_ne (by decide)
  have hD : ((40320 : ℤ) : Fp) ≠ 0 := int_ne (by decide)
  have hM : (((45360 * (128 * 127 * 126 * 125 * 124 * 123 * 122 * 121) -
      40320 * (128 * 127 * 126 * 125 * 124 * 123 * 122 * 120)) : ℤ) : Fp) ≠ 0 := int_ne (by decide)
  have h : ∀ A C E F B D : Fp, A * B⁻¹ * (C * D⁻¹) - E * D⁻¹ * (F * B⁻¹) = (A * C - E * F) * (B⁻¹ * D⁻¹) :=
    fun _ _ _ _ _ _ => by ring
  rw [h]
  refine mul_ne_zero ?_ (mul_ne_zero (inv_ne_zero hB) (inv_ne_zero hD))
  push_cast at hM ⊢
  exact hM

def at7 (e0 e1 : Fp) : Fp := (e0 * wt seat8 1 - wt seat8 0 * e1) / det
def at8 (e0 e1 : Fp) : Fp := (wt seat7 0 * e1 - e0 * wt seat7 1) / det

theorem cramer (e0 e1 : Fp) : wt seat7 0 * at7 e0 e1 + wt seat8 0 * at8 e0 e1 = e0 ∧
    wt seat7 1 * at7 e0 e1 + wt seat8 1 * at8 e0 e1 = e1 := by
  have h := det_ne
  unfold at7 at8
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; unfold det; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; unfold det; ring
end MoulinHelped.Packed.CoordinatorWitness.Pair
