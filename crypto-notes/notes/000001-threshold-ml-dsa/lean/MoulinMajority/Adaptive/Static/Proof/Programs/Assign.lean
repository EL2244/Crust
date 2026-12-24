-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Assign`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Plan
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem assign_cursor (c : List (Relation Affine)) (n : Bool → ℕ) (b : Bool) : (assign c n).2 b = n b + masksOf c b := by
  induction c generalizing n with
  | nil => simp [assign, masksOf]
  | cons x l ih =>
    simp only [assign, ih, masksOf, List.countP_cons]
    split_ifs with h₁ h₂ h₂ <;> simp_all [masksOf]; omega
theorem results_cons (x : Relation Affine) (l : List (Relation Affine)) (n : Bool → ℕ) (y : Fp) (ys : List Fp) :
    results (x :: l) n (y :: ys) = (y, x.mask.elim 0 (fun b => cell b (n b)) + y • (1 : Affine)) ::
      results l (fun b => if x.mask = some b then n b + 1 else n b) ys := rfl
theorem results_fitted : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp), y.length = c.length →
    List.Forall₂ Fitted c (results c n y)
  | [], _, [], _ => .nil
  | x :: l, n, y :: ys, h => by
    rw [results_cons]
    refine .cons (fun hm => by simp [hm]) (results_fitted l _ ys (by simpa using h))
theorem results_masked : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp), y.length = c.length →
    ∀ z ∈ c.zip (results c n y), ∀ b, z.1.mask = some b →
      ∃ N, n b ≤ N ∧ N < n b + masksOf c b ∧ z.2.2 = cell b N + z.2.1 • (1 : Affine)
  | [], _, [], _ => by simp
  | x :: l, n, y :: ys, h => by
    intro z hz b hb
    rw [results_cons, List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · change x.mask = some b at hb
      refine ⟨n b, le_rfl, ?_, by simp [hb]⟩
      simp [masksOf, hb]
    · obtain ⟨N, h₁, h₂, h₃⟩ := results_masked l _ ys (by simpa using h) z hz b hb
      refine ⟨N, ?_, ?_, h₃⟩ <;> split_ifs at h₁ h₂ with hx <;> simp [masksOf, hx] at h₂ ⊢ <;> omega
end MoulinMajority.Adaptive
