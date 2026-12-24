import Glaze.Menu.Statement.Sums

/-! # Opened sums do not read the key: proofs -/

namespace Glaze.Menu

open Finset

variable {N : ℕ} {κ : Type}

/-- The sets of `z` parties between `P` and `H`. -/
theorem card_inner (H P : Finset (Fin N)) (z : ℕ) (hz : P.card ≤ z) :
    ((univ.filter fun Z : Finset (Fin N) => P ⊆ Z ∧ Z.card = z).filter (· ⊆ H)).card =
      if P ⊆ H then (H.card - P.card).choose (z - P.card) else 0 := by
  split_ifs with hP
  · rw [← card_filter_powersetCard_subset P H z hP hz]
    congr 1
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
    tauto
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro Z hZ hH
    exact hP ((mem_filter.1 hZ).2.1.trans hH)

theorem sum_known (H P : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ) (z : ℕ) (hz : P.card ≤ z) :
    ∑ Z ∈ univ.filter (fun Z => P ⊆ Z ∧ Z.card = z), n Z =
      ∑ Z ∈ univ.filter (fun Z => P ⊆ Z ∧ Z.card = z), known H s n Z +
        ((if P ⊆ H then (H.card - P.card).choose (z - P.card) else 0 : ℕ) : ℤ) • s := by
  rw [← card_inner H P z hz, natCast_zsmul, ← sum_const, sum_filter (p := fun Z => Z ⊆ H), ← sum_add_distrib]
  refine sum_congr rfl fun Z _ => ?_
  unfold known
  split_ifs <;> simp

theorem opened_eq (h : ℕ) (c : ℕ → ℤ) (H P : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ) :
    opened h c n P = opened h c (known H s n) P + (if P ⊆ H then leftO H.card P.card h c else 0) • s := by
  unfold opened leftO
  rw [sum_congr rfl fun z hz => by rw [sum_known H P s n z (mem_Icc.1 hz).1, smul_add, smul_smul], sum_add_distrib,
    ← sum_smul]
  congr 2
  split_ifs <;> simp

theorem sumsClaim : SumsClaim := fun _ h _ c H P s n =>
  ⟨opened_eq h c H P s n, fun h0 => by rw [opened_eq h c H P s n, h0, ite_self, zero_smul, add_zero]⟩

theorem classes_meet : ∀ cl ∈ classes, cl.2.length = 4 ∧ ∀ kind ∈ sizes.zip cl.2,
    kind.2.length = cl.1 + 1 - kind.1 ∧ leftO (25 - 17 + 1) kind.1 cl.1 (numbers kind) = 0 := by
  decide +kernel

theorem classesClaim : ClassesClaim := fun cl hcl =>
  ⟨(classes_meet cl hcl).1, fun kind hk => ⟨((classes_meet cl hcl).2 kind hk).1, ((classes_meet cl hcl).2 kind hk).2,
    fun κ H P s n hH hP => (sumsClaim 25 cl.1 κ _ H P s n).2 (by rw [hH, hP]; exact ((classes_meet cl hcl).2 kind hk).2)⟩⟩

end Glaze.Menu
