import Rime.Counted.Claim
namespace Rime.Counted.Numbers
open Finset
variable (c : ℕ → ℕ) (j : ℕ)
def allTiers : ℕ := ∑ t ∈ range 6, let d (n : ℕ) := c (60 + 80 * j + (4 + 12 * t + n)); d 2 + d 3 * d 1 + (d 4 + d 5 * d 1 + d 6 * 100) * 100 + d 7 * 148000
def further : ℕ := ∑ t ∈ range 6, let d (n : ℕ) := c (60 + 80 * j + (4 + 12 * t + n)); d 8 + d 9 * 100 + d 10 * 148000
def Good (r s k : ℕ) : Prop := let d (n : ℕ) := c (60 + 80 * j + n); let K := (k - 10) * 148000
  (∀ q < 12, 20 * units c 100 148000 j (8 * (r * q + r - 1) + 1) 1 ≤ K * (q + 1)) ∧ 20 * further c j ≤ K ∧
  20 * ((d 0 + 32 * d 1) * (8 * r) + d 2 * 148000 * s) ≤ K ∧
  20 * ((d 0 + 32 * d 1) * (8 * r * 13) + d 2 * 148000 * (s * 12 + (8 * r - 7 + d 3) / 1088) + allTiers c j) ≤ K * 13
instance {r s k} : Decidable (Good c j r s k) := by unfold Good; infer_instance
variable {c j}
theorem units_wide {w w' : ℕ} (h : w ≤ w') (a g p : ℕ) : units c a g j w p ≤ units c a g j w' p := by
  have := Nat.size_le_size h
  unfold units
  refine Nat.add_le_add (by gcongr) (sum_le_sum fun t _ => ?_)
  dsimp only
  split_ifs with u u'
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · gcongr
theorem units_more (w p : ℕ) : units c 100 148000 j w p ≤ units c 100 148000 j w 1 + further c j * (p - 1) := by
  unfold units further
  rw [Nat.add_assoc _ (∑ t ∈ range 6, _), sum_mul, ← sum_add_distrib]
  refine Nat.add_le_add_left (sum_le_sum fun t _ => ?_) _
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · simp only [Nat.sub_self, mul_zero, add_zero, le_refl]
theorem units_all (w : ℕ) (h : w.size ≤ 32) : units c 100 148000 j w 1 ≤ (c (60 + 80 * j + 0) + 32 * c (60 + 80 * j + 1)) * w +
    c (60 + 80 * j + 2) * 148000 * ((w + c (60 + 80 * j + 3)) / 1088) + allTiers c j := by
  unfold units allTiers
  refine Nat.add_le_add (Nat.add_le_add_right ?_ _) (sum_le_sum fun t _ => ?_)
  · have := Nat.mul_le_mul_left (c (60 + 80 * j + 1) * w) h
    rw [Nat.add_mul]; exact Nat.add_le_add_left (this.trans_eq (by ring)) _
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    have := min_le_right w (c (60 + 80 * j + (4 + 12 * t + 1)))
    gcongr
theorem Good.ratio {r s k : ℕ} (h : Good c j r s k) (hr : r = 136 ∧ s = 1 ∨ r = 168 ∧ s = 2) (n : ℕ) (hn : n < 2 ^ 28) (p : ℕ) :
    20 * units c 100 148000 j (8 * n + 1) p ≤ (k - 10) * 148000 * (n / r + max 1 p) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have one : 20 * units c 100 148000 j (8 * n + 1) 1 ≤ (k - 10) * 148000 * (n / r + 1) := by
    by_cases hq : n / r < 12
    · refine le_trans (Nat.mul_le_mul_left _ (units_wide ?_ ..)) (h₁ _ hq)
      rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    obtain ⟨q, e⟩ : ∃ q, n / r = q + 12 := ⟨n / r - 12, by omega⟩
    have a := units_all (c := c) (j := j) (8 * n + 1) (Nat.size_le.2 (by omega))
    have b : 8 * n + 1 ≤ 8 * r * 13 + 8 * r * q := by rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    have d : (8 * n + 1 + c (60 + 80 * j + 3)) / 1088 ≤ s * 12 + (8 * r - 7 + c (60 + 80 * j + 3)) / 1088 + s * q := by
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have b := Nat.mul_le_mul_left (c (60 + 80 * j + 0) + 32 * c (60 + 80 * j + 1)) b
    have d := Nat.mul_le_mul_left (c (60 + 80 * j + 2) * 148000) d
    have f := Nat.mul_le_mul_right q h₃
    dsimp only at h₄ f
    rw [e]; nlinarith
  have more := units_more (c := c) (j := j) (8 * n + 1) p
  have f := Nat.mul_le_mul_right (p - 1) h₂
  rw [show n / r + max 1 p = n / r + 1 + (p - 1) by omega]
  nlinarith
end Rime.Counted.Numbers
