import Mathlib
import CountConstants
import TensorLayerCount
open Polynomial Finset
namespace ShortnessTest
variable {Z : Type*} [AddCommGroup Z]

/-! ## big_entry_pass -/
open Classical in
/-- Only the tested entry s_(i*) needs degree < m0; nothing is assumed of the others. -/
theorem big_entry_pass (S : Size Z) (L : List Layer) (s : Idx L → PolynomialModule ℤ Z) (i : Idx L)
    (m0 : ℕ) (hdeg : ∀ k, m0 ≤ k → (s i).coeff k = 0) (η : ℝ)
    (hbig : ∃ k, 2 ^ L.length * c L.length ((m0 + 1) / 2 - 1) * η < S.N ((s i).coeff k)) :
    ((univ.filter fun a : Coin L => Le S (yv L a s) η).card : ℝ) / Fintype.card (Coin L) ≤ pr L := by
  refine test_pass_bound (Le S) (fun _ _ _ _ => Le.sub) L s i η fun Δ h1 h2 => ?_
  refine big_entry_fact S _ Δ h2 _ m0 hdeg ?_
  obtain ⟨k, hk⟩ := hbig
  exact ⟨k, by rw [h1]; linarith⟩

/-- centred l_inf on (Z_q)^ι, any q -/
def cn {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) : ℕ :=
  univ.sup fun i => (x i).valMinAbs.natAbs
theorem cn_add {q : ℕ} {ι : Type*} [Fintype ι] (x y : ι → ZMod q) : cn (x + y) ≤ cn x + cn y := by
  apply Finset.sup_le; intro i _
  have h1 : (x i).valMinAbs.natAbs ≤ cn x :=
    le_sup (f := fun i => (x i).valMinAbs.natAbs) (mem_univ i)
  have h2 : (y i).valMinAbs.natAbs ≤ cn y :=
    le_sup (f := fun i => (y i).valMinAbs.natAbs) (mem_univ i)
  have h3 := ZMod.natAbs_valMinAbs_add_le (x i) (y i)
  have h4 := Int.natAbs_add_le (x i).valMinAbs (y i).valMinAbs
  simp only [Pi.add_apply]; omega
def centred (q : ℕ) (ι : Type*) [Fintype ι] : Size (ι → ZMod q) where
  N x := cn x
  add x y := by exact_mod_cast cn_add x y
  neg x := by simp [cn, ZMod.natAbs_valMinAbs_neg]

open Classical in
/-- The instance: Z_q^4 centred, any q, mu=2, D=(213,134), m0=8, B0=80 eta. -/
theorem layer_Zq4 (q : ℕ) (l1 l2 : Layer) (h1 : l1.D = 213) (h2 : l2.D = 134)
    (s : Idx [l2, l1] → PolynomialModule ℤ (Fin 4 → ZMod q)) (i : Idx [l2, l1])
    (hdeg : ∀ k, 8 ≤ k → (s i).coeff k = 0) (η : ℝ)
    (hbig : ∃ k, 80 * η < cn ((s i).coeff k)) :
    ((univ.filter fun a : Coin [l2, l1] => Le (centred q (Fin 4)) (yv _ a s) η).card : ℝ) /
      Fintype.card (Coin [l2, l1]) ≤ 1327 / 1000 / 2 ^ 134 := by
  refine (big_entry_pass (centred q (Fin 4)) _ s i 8 hdeg η ?_).trans (num2 l1 l2 h1 h2)
  obtain ⟨k, hk⟩ := hbig
  have : (2 : ℝ) ^ 2 * (c 2 3 : ℝ) = 80 := by exact_mod_cast slacks.2.1
  exact ⟨k, by simpa [this, centred] using hk⟩

#print axioms big_entry_pass
#print axioms layer_Zq4
end ShortnessTest
