import Rejected.BoxesProb
import Rejected.Cells
open Finset Real
namespace Rejected
noncomputable section
open Classical
namespace Bridge

open Boxes

variable {α β X : Type}

theorem prob_true {s : Finset α} (hs : s.Nonempty) {p : α → Prop} (h : ∀ x ∈ s, p x) : prob s p = 1 := by
  unfold prob; rw [filter_true_of_mem h]
  exact div_self (by exact_mod_cast (card_pos.2 hs).ne')

theorem sum_prob_and [Fintype X] (s : Finset α) (f : α → X) (g : X → α → Prop) :
    ∑ x, prob s (fun a => f a = x ∧ g x a) = prob s (fun a => g (f a) a) := by
  unfold prob
  rw [← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)), Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, rfl, h3⟩; exact ⟨⟨h1, h3⟩, rfl⟩
  · rintro ⟨⟨h1, h3⟩, rfl⟩; exact ⟨h1, rfl, h3⟩

theorem sum_prob [Fintype X] {s : Finset α} (hs : s.Nonempty) (f : α → X) :
    ∑ x, prob s (fun a => f a = x) = 1 := by
  have := sum_prob_and s f (fun _ _ => True)
  rw [prob_true hs (fun _ _ => trivial)] at this
  rw [← this]
  exact sum_congr rfl fun x _ => prob_congr fun a _ => (and_iff_left trivial).symm

theorem Delta_nonneg {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (A : J → I → ZMod q) : 0 ≤ Delta a b A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => w_nonneg ha _) (prod_nonneg fun _ _ => w_nonneg hb _)

end Bridge
end
end Rejected
