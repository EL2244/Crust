import Rejected.Bridge
import Rejected.PassAux
open Finset Real
namespace Rejected
noncomputable section
open Classical
namespace Entropy
open Fips Cells

theorem avg_ind {α J β : Type} [Fintype J] [DecidableEq β] (s : Finset α) (f : α → J → β) (C : J → Finset β) :
    avg s (fun y => ∏ j, if f y j ∈ C j then (1 : ℝ) else 0) = prob s (fun y => ∀ j, f y j ∈ C j) := by
  rw [Pass.prob_eq_sum]
  unfold avg
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ∀ j, f y j ∈ C j
  · rw [if_pos h]; exact prod_eq_one fun j _ => if_pos (h j)
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

/-- Lemma 1 for one box. -/
theorem one {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S : I → Finset Zq) (hS : ∀ i, IsIval (S i)) (hlen : ∀ i, b ≤ (S i).card)
    (C : J → Finset Zq) (hC : ∀ j, IsIval (C j)) (hl : ∀ j, (C j).Nonempty → a ≤ (C j).card)
    (A : J → I → Zq) (v : J → Zq) :
    |prob (Fintype.piFinset S) (fun y => ∀ j, app A y j - v j ∈ C j) - ∏ j, ((C j).card : ℝ) / q|
      ≤ Delta a b A * ∏ j, ((C j).card : ℝ) / q := by
  have key := Pass.box1 (C := Unit) ha hb S hS hlen (fun j _ x => if x ∈ C j then (1 : ℝ) else 0)
    (fun j => ((C j).card : ℝ)) (fun j _ x => by split_ifs <;> norm_num)
    (fun j => by
      rw [Fintype.sum_unique, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 (card_le_card fun x hx => (mem_filter.1 hx).2))
    (fun j => by
      rw [Fintype.sum_unique]
      have e : (fun x : Zq => (((if x ∈ C j then (1 : ℝ) else 0 : ℝ)) : ℂ)) = Boxes.ind (C j) := by
        funext x; unfold Boxes.ind
        by_cases hx : x ∈ C j
        · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
        · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
      rw [e]
      by_cases hn : (C j).Nonempty
      · refine (Boxes.tv_ind (hC j)).trans ?_
        rw [le_div_iff₀ ha]; have := hl j hn; linarith
      · have : tv (Boxes.ind (C j)) = 0 := by
          unfold tv
          refine sum_eq_zero fun x _ => ?_
          unfold Boxes.ind
          rw [if_neg fun h => hn ⟨_, h⟩, if_neg fun h => hn ⟨_, h⟩, sub_self, norm_zero]
        rw [this]; exact div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ha.le) A v
  refine le_trans (le_of_eq ?_) (le_trans (single_le_sum (f := fun _ : J → Unit =>
      |avg (Fintype.piFinset S) (fun y => ∏ j, if app A y j - v j ∈ C j then (1 : ℝ) else 0)
        - avg univ (fun U : J → Zq => ∏ j, if U j ∈ C j then (1 : ℝ) else 0)|)
      (fun _ _ => abs_nonneg _) (mem_univ (fun _ => ()))) key)
  rw [avg_ind _ (fun y j => app A y j - v j) C, avg_ind univ (fun (U : J → Zq) j => U j) C, Cells.prob_pi]

variable {γ2 : ℕ} (hγ : γ2 = (q - 1) / 88 ∨ γ2 = (q - 1) / 32)
include hγ

theorem card_cell_le (h : Zq) : (cell γ2 h).card ≤ 2 * γ2 + 1 := by
  obtain ⟨n, lo, hlo, h1, h2⟩ := decomp_spec hγ h
  have hs : cell γ2 h ⊆ ival q (2 * γ2 * n - γ2) (2 * γ2 * n + γ2) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (h1 x).1 (mem_cell.1 hx)
    rw [mem_Icc] at ht
    exact mem_ival.2 ⟨_, by omega, by omega, rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [Int.card_Icc]; omega

end Entropy
end
end Rejected
