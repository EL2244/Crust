import OutsideTables.Statement.Signers
import MoulinTables.Witness.Rows

/-! # The rows of proofs/outside-tables.md meet the bounds on a profile -/
noncomputable section
namespace OutsideTables.Witness
open Common Finset Function Classical
open MoulinTables (Row)
open MoulinTables.Witness (turned card_turned)

/-- There are `n + 1` helpers. The makers and keepers of an item are arcs that start at its name, the widths are the least ones, and the ranking is Moulin's. -/
def row (n h N T T₁ T₂ most : ℕ) : Profile where
  M := n + 1
  h := h
  N := N
  T := T
  T₁ := T₁
  T₂ := T₂
  seeds := (n + 1).choose h - 1
  most := most
  wide a := turned n T₁ a
  narrow a := turned n T₂ a
  keeper y t := Fin.ofNat (n + 1) t + Fin.ofNat (n + 1) (named y)
  dev := (√((Row.three.smooth₁ + 32 * 1183 ^ 2) / (T₁ - h : ℕ)), √((Row.three.smooth₂ + 1200 ^ 2) / (T₂ - h : ℕ)))
  rank := Moulin.ranked
theorem mem_turned {n T c : ℕ} {j : Fin (n + 1)} (h : j.val < T) : j + Fin.ofNat (n + 1) c ∈ turned n T c :=
  mem_map.2 ⟨j, by simpa using h, rfl⟩
theorem choose_le : ∀ M ≤ 25, ∀ h ≤ 25, M.choose h ≤ 5200300 := by decide +kernel
theorem row_ok {n h N T T₁ T₂ most : ℕ} (a : n + 1 ≤ 25) (d₁ : h + 1 ≤ T₁) (d₂ : T₁ ≤ T₂) (e : T₂ ≤ n + 1) : (row n h N T T₁ T₂ most).Ok := by
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have c := choose_le _ a h (by omega)
  have c' := Nat.choose_pos (show h ≤ n + 1 by omega)
  have v (t : Fin (h + 1)) : (Fin.ofNat (n + 1) t).val = t := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨show #(univ : Finset (Fin (n + 1))) + h < 2 * (n + 1) by rw [card_univ, Fintype.card_fin]; omega, ⟨by simp only [row]; omega, by simp only [row]; omega, d₁, d₁.trans d₂⟩,
    fun _ => ⟨fun _ => card_turned (d₂.trans e) _, fun _ => card_turned e _⟩,
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) (Nat.sub_pos_of_lt d₁), w (by positivity) (Nat.sub_pos_of_lt (d₁.trans d₂))⟩,
    MoulinTables.Honest.ranked_injective⟩, fun _ => ?_, fun y t t' x => ?_, fun _ t => mem_turned ((v t).trans_lt (t.2.trans_le d₁))⟩
  · exact map_subset_map.2 fun j hj => by simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega
  · exact Fin.ext ((v t).symm.trans ((congrArg Fin.val (add_right_cancel x)).trans (v t')))
theorem row_seeds {n h N T T₁ T₂ most : ℕ} (a : h ≤ n + 1) : (row n h N T T₁ T₂ most).seeds + 1 = (n + 1).choose h :=
  Nat.sub_add_cancel (Nat.choose_pos a)

/-- The numbers `(M, h, T₁, T₂)` of the rows. -/
def sizes : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1, 2, 3), (4, 1, 2, 3), (5, 2, 3, 5), (7, 2, 3, 4), (10, 3, 5, 6), (13, 4, 6, 9), (13, 6, 9, 13), (17, 8, 12, 17), (19, 6, 9, 13), (25, 8, 11, 17),
    (25, 12, 18, 25)]
/-- **All rows are in bounds,** for each number of holders, threshold and size of batches, with an honest majority of helpers and one seed for each set of `h`. -/
theorem rows_ok : ∀ s ∈ sizes, ∀ N T most : ℕ, let p := row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 most
    p.Ok ∧ p.M = s.1 ∧ 2 * p.h + 1 ≤ p.M ∧ p.M ≤ 25 ∧ p.T₂ ≤ 25 ∧ p.seeds + 1 = p.M.choose p.h ∧ p.rank = Moulin.ranked := by
  intro s hs N T most
  have : 1 ≤ s.1 ∧ s.1 ≤ 25 ∧ 2 * s.2.1 + 1 ≤ s.1 ∧ s.2.1 + 1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ s.2.2.2 ∧ s.2.2.2 ≤ s.1 := by revert s; decide
  refine ⟨row_ok (by omega) (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_, row_seeds (by omega), by rw [row]⟩ <;> simp only [row] <;> omega

end OutsideTables.Witness
