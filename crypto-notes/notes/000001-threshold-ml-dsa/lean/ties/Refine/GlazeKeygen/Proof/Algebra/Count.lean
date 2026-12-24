import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
/-! # Counting groups by their members inside and outside a set -/
namespace Refine.GlazeKeygen.Count
open Finset

theorem cut_range (p n : ℕ) (f : ℕ → ℤ) :
    ∑ b ∈ range (p + 1), (p.choose b : ℤ) * (if b < n then f b else 0) = ∑ b ∈ range n, (p.choose b : ℤ) * f b := by
  have h1 : ∑ b ∈ range (p + 1), (p.choose b : ℤ) * (if b < n then f b else 0) =
      ∑ b ∈ range (p + 1 + n), (p.choose b : ℤ) * (if b < n then f b else 0) :=
    sum_subset (range_subset_range.2 (by omega)) fun b _ h => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp
  have h2 : ∑ b ∈ range n, (p.choose b : ℤ) * (if b < n then f b else 0) =
      ∑ b ∈ range (p + 1 + n), (p.choose b : ℤ) * (if b < n then f b else 0) :=
    sum_subset (range_subset_range.2 (by omega)) fun b _ h => by rw [if_neg (by simpa using h), mul_zero]
  rw [h1, ← h2]
  exact sum_congr rfl fun b hb => by rw [if_pos (mem_range.1 hb)]

theorem diag (p r n : ℕ) (t : ℕ → ℕ → ℤ) :
    ∑ b ∈ range (p + 1), (p.choose b : ℤ) * ∑ j ∈ range (r + 1), (r.choose j : ℤ) * (if b + j < n then t b j else 0) =
      ∑ a ∈ range n, ∑ b ∈ range (a + 1), (p.choose b * r.choose (a - b) : ℕ) * t b (a - b) := by
  rw [sum_range_diag_flip n fun b j => ((p.choose b * r.choose j : ℕ) : ℤ) * t b j]
  have : ∀ b, ∑ j ∈ range (r + 1), (r.choose j : ℤ) * (if b + j < n then t b j else 0) =
      if b < n then ∑ j ∈ range (n - b), (r.choose j : ℤ) * t b j else 0 := fun b => by
    split
    · rw [← cut_range r (n - b) (t b)]
      exact sum_congr rfl fun j _ => by congr 1; exact if_congr (by omega) rfl rfl
    · exact sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
  simp only [this, cut_range, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by push_cast; ring

variable {U S : Finset ℕ} {i : ℕ} (hU : i ∈ U) (hS : i ∈ S)
include hU hS
theorem split (t : ℕ → ℕ → ℤ) : ∑ G ∈ U.powerset with i ∈ G, t (#(G ∩ S) - 1) #(G \ S) =
    ∑ X ∈ ((U ∩ S).erase i).powerset, ∑ Y ∈ (U \ S).powerset, t #X #Y := by
  rw [← sum_product']
  refine sum_nbij' (fun G => ((G ∩ S).erase i, G \ S)) (fun x => insert i (x.1 ∪ x.2)) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_powerset, mem_product] at hG ⊢
    exact ⟨erase_subset_erase _ (inter_subset_inter_right hG.1), sdiff_subset_sdiff hG.1 (Subset.refl _)⟩
  · intro x hx
    simp only [mem_filter, mem_powerset, mem_product] at hx ⊢
    refine ⟨insert_subset hU (union_subset (hx.1.trans ((erase_subset _ _).trans inter_subset_left)) (hx.2.trans sdiff_subset)), mem_insert_self ..⟩
  · intro G hG
    simp only [mem_filter, mem_powerset] at hG
    ext u
    by_cases e : u = i <;> by_cases s : u ∈ S <;> simp [e, s, hG.2]
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    have a (u) (h : u ∈ x.1) := mem_erase.1 (hx.1 h)
    have b (u) (h : u ∈ x.2) := mem_sdiff.1 (hx.2 h)
    ext u
    · simp only [mem_erase, mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨e, h | h | h, s⟩
        exacts [absurd h e, h, absurd s (b u h).2]
      · exact fun h => ⟨(a u h).1, .inr (.inl h), (mem_inter.1 (a u h).2).2⟩
    · simp only [mem_sdiff, mem_insert, mem_union]
      constructor
      · rintro ⟨h | h | h, s⟩
        exacts [absurd (h ▸ hS) s, absurd (mem_inter.1 (a u h).2).2 s, h]
      · exact fun h => ⟨.inr (.inr h), (b u h).2⟩
  · intro G hG
    simp only [mem_filter, mem_powerset] at hG
    rw [card_erase_of_mem (mem_inter.2 ⟨hG.2, hS⟩)]

/-- The groups of at most n members that hold i, by their further members inside S and their members outside. -/
theorem groups (n : ℕ) (t : ℕ → ℕ → ℤ) : ∑ G ∈ U.powerset with i ∈ G ∧ #G ≤ n, t (#(G ∩ S) - 1) #(G \ S) =
    ∑ a ∈ range n, ∑ b ∈ range (a + 1), ((#(U ∩ S) - 1).choose b * (#(U \ S)).choose (a - b) : ℕ) * t b (a - b) := by
  rw [← diag, ← filter_filter, sum_filter (s := {G ∈ U.powerset | i ∈ G})]
  have e : ∀ G ∈ U.powerset.filter (i ∈ ·), (if #G ≤ n then t (#(G ∩ S) - 1) #(G \ S) else 0) =
      (fun b j => if b + j < n then t b j else 0) (#(G ∩ S) - 1) #(G \ S) := fun G hG => by
    have h1 := card_inter_add_card_sdiff G S
    have h2 : 0 < #(G ∩ S) := card_pos.2 ⟨i, mem_inter.2 ⟨(mem_filter.1 hG).2, hS⟩⟩
    exact if_congr (by omega) rfl rfl
  refine (sum_congr rfl e).trans ((split hU hS fun b j => if b + j < n then t b j else 0).trans ?_)
  have (b : ℕ) := sum_powerset_apply_card (x := U \ S) fun j => if b + j < n then t b j else 0
  simp only [this]
  rw [sum_powerset_apply_card fun b => ∑ j ∈ range (#(U \ S) + 1), (#(U \ S)).choose j • if b + j < n then t b j else 0,
    card_erase_of_mem (mem_inter.2 ⟨hU, hS⟩)]
  simp only [nsmul_eq_mul]

/-- The same, by the members outside. -/
theorem groups' (n : ℕ) (t : ℕ → ℕ → ℤ) : ∑ G ∈ U.powerset with i ∈ G ∧ #G ≤ n, t (#G - 1) #(G \ S) =
    ∑ a ∈ range n, ∑ j ∈ range (min a #(U \ S) + 1), ((#(U \ S)).choose j * (#(U ∩ S) - 1).choose (a - j) : ℕ) * t a j := by
  have e : ∀ G ∈ U.powerset.filter (fun G => i ∈ G ∧ #G ≤ n), t (#G - 1) #(G \ S) =
      (fun b j => t (b + j) j) (#(G ∩ S) - 1) #(G \ S) := fun G hG => by
    have h1 := card_inter_add_card_sdiff G S
    have h2 : 0 < #(G ∩ S) := card_pos.2 ⟨i, mem_inter.2 ⟨(mem_filter.1 hG).2.1, hS⟩⟩
    simp only; congr 1; omega
  refine (sum_congr rfl e).trans ((groups hU hS n fun b j => t (b + j) j).trans (sum_congr rfl fun a _ => ?_))
  rw [← sum_flip]
  refine Eq.symm ((sum_subset (range_subset_range.2 (by omega : min a #(U \ S) + 1 ≤ a + 1)) fun j h1 h2 => ?_).trans
    (sum_congr rfl fun j hj => ?_))
  · rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h1 h2; omega)]; simp
  · have := mem_range.1 hj
    rw [show a - (a - j) = j by omega, show a - j + j = a by omega, mul_comm (Nat.choose _ j)]

end Refine.GlazeKeygen.Count
