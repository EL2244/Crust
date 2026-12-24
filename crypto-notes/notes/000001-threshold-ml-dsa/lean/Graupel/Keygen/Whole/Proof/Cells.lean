import Graupel.Keygen.Whole.Statement.Rows
/-! # Key generation: sums over the long row, cut by the kinds of values -/
namespace Graupel.Keygen.Whole.Cells
open Finset
variable {M : Type*} [AddCommMonoid M]

theorem sum_place (g : Place → M) : ∑ p, g p = ∑ a, ∑ k, g (.sk a k) + ∑ a, ∑ k, g (.square a k) + ∑ k, g (.ok k) +
    ∑ j, ∑ n, g (.lock j n) + ∑ j, ∑ k, g (.product j k) + ∑ i, g (.s1 i) + ∑ i, g (.s2 i) + ∑ k, g (.auto k) := by
  rw [← (proxy_equiv% Place).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, add_assoc]
  rfl
theorem sum_bare (g : Bare → M) : ∑ x, g x =
    ∑ i, g (.mask i) + ∑ r, g (.second r) + ∑ r, g (.third r) + ∑ d, g (.digit d) + ∑ k, g (.gamma k) := by
  rw [← (proxy_equiv% Bare).sum_comp]
  simp only [Fintype.sum_sum_type, add_assoc]
  rfl
theorem sum_cell (g : Cell → M) : ∑ c, g c = ∑ p, g (.secret p) + ∑ b, g (.bit b) + ∑ x, g (.bare x) := by
  rw [← (proxy_equiv% Cell).sum_comp]
  simp only [Fintype.sum_sum_type, add_assoc]
  rfl
theorem sum_form (g : Form → M) : ∑ f, g f = ∑ b, g (.bit b) + ∑ r, g (.second r) + ∑ r, g (.third r) + ∑ d, g (.digit d) := by
  rw [← (proxy_equiv% Form).sum_comp]
  simp only [Fintype.sum_sum_type, add_assoc]
  rfl
theorem sum_target (g : Target → M) :
    ∑ t, g t = ∑ l, ∑ c, g (.rows l c) + ∑ c, g (.key c) + ∑ l, ∑ c, g (.shares l c) := by
  rw [← (proxy_equiv% Target).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, add_assoc]
  rfl
/-- A function that is 0 off the places `auto` has its sum there, and the same for `ok`. -/
theorem sum_auto (g : Place → M) (h : ∀ p, (∀ k, p ≠ .auto k) → g p = 0) : ∑ p, g p = ∑ k, g (.auto k) :=
  (Fintype.sum_of_injective _ (fun _ _ => Place.auto.inj) _ _ (fun p n => h p fun k e => n ⟨k, e.symm⟩) fun _ => rfl).symm
theorem sum_ok (g : Place → M) (h : ∀ p, (∀ k, p ≠ .ok k) → g p = 0) : ∑ p, g p = ∑ k, g (.ok k) :=
  (Fintype.sum_of_injective _ (fun _ _ => Place.ok.inj) _ _ (fun p n => h p fun k e => n ⟨k, e.symm⟩) fun _ => rfl).symm
theorem digit_zero (k : ℕ) : Checks.digit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Checks.digit, Function.iterate_succ_apply]; exact ih
end Graupel.Keygen.Whole.Cells
