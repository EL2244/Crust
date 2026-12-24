import Seed.Proof.SessionField
import Seed.Proof.SessionHidden
/-! # The claims on the session -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

theorem holds (hw : w.Ok N B ε η) : w.Holds Y N B ε η := by
  intro rule real 𝒜 n l hn hl
  have hs := split_le (rule := rule) hw real 𝒜 l (calls_congr hl fun x => by cases x <;> rfl)
  have ne := fun E => Tree.prob_ne_top (rep rule real) 𝒜 E
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [play_eq]
  · simp [Tree.prob, not_twoRecords hw, Tree.val_const]
  · refine le_trans (ENNReal.toReal_mono (ne _) (Tree.prob_mono _ _ fun _ z xs h hf => ?_)) hs
    exact h.elim (not_falseTable hw hf) fun h => h.elim (not_falseCarry hw hf) fun h => h.elim (not_noField hw hf)
      fun h => h.elim (not_twoRecords hw) fun h => h.elim (not_bent hf) (not_few hw hf)
  · refine le_trans ?_ (add_le_add (otherValue_le (rule := rule) hw real 𝒜 n
      (calls_congr hn fun x => by cases x <;> rfl)) hs)
    rw [← ENNReal.toReal_add (ne _) (ne _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne _, ne _⟩)
      ((Tree.prob_mono _ _ fun _ z xs h => ?_).trans (Tree.prob_or_le _ _ _ _))
    by_cases hf : Fit (after rule z xs)
    · exact .inl ⟨hf, h⟩
    · exact .inr hf
  · refine le_trans ?_ (add_le_add (falseField_le (rule := rule) hw real 𝒜 n hn) hs)
    rw [← ENNReal.toReal_add (ne _) (ne _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne _, ne _⟩)
      ((Tree.prob_mono _ _ fun _ z xs h => ?_).trans (Tree.prob_or_le _ _ _ _))
    by_cases hf : Fit (after rule z xs)
    · exact .inl ⟨hf, h⟩
    · exact .inr hf
theorem claim (w : Frame p Pr A K G Col k) : w.Claim Y := fun _ _ _ _ hw => ⟨holds hw, hidden hw⟩
end Seed.Session.Frame
