-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Within`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Assign
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem below_cell {n : Bool → ℕ} {b : Bool} {N : ℕ} (h : N < n b) : cell b N ∈ belowSub n := fun _ _ hv => hv b N h
theorem one_mem_below (n : Bool → ℕ) : (1 : Affine) ∈ belowSub n := fun _ _ _ => rfl
theorem belowSub_mono {n n' : Bool → ℕ} (h : ∀ b, n b ≤ n' b) : belowSub n ≤ belowSub n' :=
  fun _ hx v v' hv => hx v v' fun b k hk => hv b k (lt_of_lt_of_le hk (h b))
theorem masked_below {top'} {c : List (Relation Affine)} {n top : Bool → ℕ} {y : List Fp} (hy : y.length = c.length)
    (ht : ∀ b, n b + masksOf c b ≤ top b) {p : Bool → Prop} (hp : ∀ b, p b → ∀ N < top b, cell b N ∈ belowSub top') :
    Submodule.span Fp (maskedOf c (results c n y) p) ≤ belowSub top' := by
  rw [Submodule.span_le]
  rintro h ⟨z, hz, ⟨b, hb, hpb⟩, rfl⟩
  obtain ⟨N, -, hN, e⟩ := results_masked c n y hy z hz b hb
  rw [e]
  exact (belowSub top').add_mem (hp b hpb N (by have := ht b; omega)) ((belowSub top').smul_mem _ (one_mem_below _))

theorem withinOf : WithinOf := by
  intro β p top n s w cl pr A B last₁ last₂ hn hw hu hr hA hB
  induction p generalizing n s cl pr A B with
  | done b => exact ⟨hu, hr hB⟩
  | fail => trivial
  | step c k ih =>
    simp only [Program.Uses] at hu
    simp only [Program.Reads] at hr
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hu
    have ht : ∀ b, n b + masksOf c b ≤ top b := fun b => by have := u4 b; have := hn b; omega
    simp only [Program.Within]
    refine ⟨u0, u2, u1.trans hw, u3, fun b => by rw [assign_cursor]; exact ht b,
      fun x hx => ⟨hA (hr.1 x hx).1, fun z hz => ⟨hA ((hr.1 x hx).2 z hz).1, hA ((hr.1 x hx).2 z hz).2⟩⟩, fun y hy => ?_⟩
    have hf := results_fitted c n y hy
    have e : (fun b => top b - (assign c n).2 b) = fun b => top b - n b - masksOf c b :=
      funext fun b => by rw [assign_cursor, Nat.sub_sub]
    refine ih (results c n y) (assign c n).2 (s - 1) (cl - c.length) (pr - productsOf c) _ _
      (fun b => by rw [assign_cursor]; exact ht b) (by rw [e]; exact u5 _ hf.length_eq.symm) (hr.2 _ hf)
      (sup_le hA (masked_below (p := fun _ => True) hy ht fun b _ N hN => below_cell hN))
      (sup_le hB (masked_below (p := fun x => x = true) hy ht fun b hb N hN => below_cell (by subst hb; simpa using hN)))
end MoulinMajority.Adaptive
