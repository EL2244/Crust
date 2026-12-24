import Glaze.Families.Statement
import Glaze.Lasting.Proof.ColumnsCells

/-! # Digits on a family, and one test in both games

The digits on `J` come from `δ` and the others from `Δ`. The values `δ` that fit a state form its cell. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Families

open Finset Glaze.Lasting
open scoped Classical

variable {Pair Col Digit : Type} [Fintype Pair] [Fintype Col] [Fintype Digit] [Fintype (Pair → Col → Digit)]
  (J : Pair → Finset Col)

/-- The digits of `δ` on `J`, and those of `Δ` elsewhere. -/
def mix (δ Δ : Pair → Col → Digit) : Pair → Col → Digit := fun p c => if c ∈ J p then δ p c else Δ p c

/-- The values `δ` whose digits on `J` fit. -/
def cell (G : Pair → Col → Finset Digit) : Finset (Pair → Col → Digit) := univ.filter fun δ => ∀ p, ∀ c ∈ J p, δ p c ∈ G p c

theorem mem_cell {G : Pair → Col → Finset Digit} {δ : Pair → Col → Digit} :
    δ ∈ cell J G ↔ ∀ p, ∀ c ∈ J p, δ p c ∈ G p c := by simp [cell]

theorem cell_univ : cell J (fun _ _ => (univ : Finset Digit)) = univ := by ext; simp [cell]

theorem card_cell (G : Pair → Col → Finset Digit) :
    #(cell J G) = ∏ p, ∏ c, if c ∈ J p then #(G p c) else Fintype.card Digit := by
  have : cell J G = Fintype.piFinset fun p => Fintype.piFinset fun c => if c ∈ J p then G p c else univ := by
    ext δ
    simp only [mem_cell, Fintype.mem_piFinset]
    refine forall₂_congr fun p c => ?_
    by_cases h : c ∈ J p <;> simp [h]
  rw [this, Fintype.card_piFinset]
  refine prod_congr rfl fun p _ => ?_
  rw [Fintype.card_piFinset]
  exact prod_congr rfl fun c _ => by split_ifs <;> rfl

/-- The swap of the digits on `J` between two values. -/
def swap : (Pair → Col → Digit) × (Pair → Col → Digit) ≃ (Pair → Col → Digit) × (Pair → Col → Digit) :=
  Function.Involutive.toPerm (fun x => (mix J x.2 x.1, mix J x.1 x.2)) fun x => by
    ext p c <;> by_cases h : c ∈ J p <;> simp [mix, h]

theorem sum_mix {M : Type} [AddCommMonoid M] (f : (Pair → Col → Digit) → M) :
    ∑ Δ, ∑ δ, f (mix J δ Δ) = Fintype.card (Pair → Col → Digit) • ∑ Δ, f Δ := by
  rw [← Fintype.sum_prod_type' (f := fun Δ δ => f (mix J δ Δ))]
  refine (Equiv.sum_comp (swap J) fun x => f x.1).trans ?_
  rw [Fintype.sum_prod_type, ← sum_nsmul]
  simp only [sum_const, card_univ]

/-- The verdict of the game without digits on `J`. -/
def Fits (t : Test Pair Col Digit) (Δ : Pair → Col → Digit) (s : State Pair Col Digit) : Prop :=
  ∀ c, if c ∈ J t.pair then (s.fits t.pair c ∩ t.pass c).Nonempty else Δ t.pair c ∈ t.pass c

variable (σ : List Bool → Test Pair Col Digit) {Δ δ : Pair → Col → Digit} {s : State Pair Col Digit}

theorem off_marked (Δ : Pair → Col → Digit) (h : (σ s.verdicts).pair ∈ s.marked) :
    stepOff J σ Δ s = ⟨false :: s.verdicts, s.marked, s.fits⟩ := if_pos h

theorem off_pass (h : (σ s.verdicts).pair ∉ s.marked) (h' : Fits J (σ s.verdicts) Δ s) :
    stepOff J σ Δ s = onPass s (σ s.verdicts) := (if_neg h).trans (if_pos h')

theorem off_fail (h : (σ s.verdicts).pair ∉ s.marked) (h' : ¬ Fits J (σ s.verdicts) Δ s) :
    stepOff J σ Δ s = onFail s (σ s.verdicts) := (if_neg h).trans (if_neg h')

theorem marked_step (Δ : Pair → Col → Digit) (s : State Pair Col Digit) : s.marked ⊆ (step σ Δ s).marked := by
  unfold step
  dsimp only
  split_ifs
  exacts [subset_rfl, subset_rfl, Set.subset_insert _ _]

theorem marked_off (Δ : Pair → Col → Digit) (s : State Pair Col Digit) : s.marked ⊆ (stepOff J σ Δ s).marked := by
  unfold stepOff
  dsimp only
  split_ifs
  exacts [subset_rfl, subset_rfl, Set.subset_insert _ _]

variable {t : Test Pair Col Digit}

/-- A pass on true digits is a pass without them. -/
theorem fits_of_pass (hδ : δ ∈ cell J s.fits) (h : ∀ c, mix J δ Δ t.pair c ∈ t.pass c) : Fits J t Δ s := fun c => by
  have := h c
  unfold mix at this
  split_ifs at this ⊢ with hc
  exacts [⟨_, mem_inter.2 ⟨(mem_cell J).1 hδ _ c hc, this⟩⟩, this]

/-- The values of a cell that pass form the cell after the pass. -/
theorem pass_iff (h : Fits J t Δ s) :
    δ ∈ cell J s.fits ∧ (∀ c, mix J δ Δ t.pair c ∈ t.pass c) ↔ δ ∈ cell J (onPass s t).fits := by
  simp only [mem_cell, onPass]
  constructor
  · rintro ⟨a, b⟩ p c hc
    by_cases e : p = t.pair
    · subst e
      have := b c
      rw [mix, if_pos hc] at this
      rw [Function.update_self]
      exact mem_inter.2 ⟨a _ c hc, this⟩
    · rw [Function.update_of_ne e]; exact a p c hc
  · intro a
    refine ⟨fun p c hc => ?_, fun c => ?_⟩
    · have := a p c hc
      by_cases e : p = t.pair
      · subst e; rw [Function.update_self] at this; exact (mem_inter.1 this).1
      · rwa [Function.update_of_ne e] at this
    · have := h c
      unfold mix
      split_ifs at this ⊢ with hc
      · have := a _ c hc
        rw [Function.update_self] at this
        exact (mem_inter.1 this).2
      · exact this

/-- On a pair that `J` does not meet, both games give one verdict. -/
theorem pass_apart (e : ¬ (J t.pair).Nonempty) (δ : Pair → Col → Digit) :
    (∀ c, mix J δ Δ t.pair c ∈ t.pass c) ↔ Fits J t Δ s := by
  rw [not_nonempty_iff_eq_empty] at e
  simp [mix, Fits, e]

theorem mix_apart {p : Pair} (e : ¬ (J p).Nonempty) (δ Δ : Pair → Col → Digit) : mix J δ Δ p = Δ p := by
  rw [not_nonempty_iff_eq_empty] at e
  funext c
  simp [mix, e]

/-- One test, summed over a cell. `F` is the value of what follows, and it vanishes after a failure of a pair that `J` meets. -/
theorem sum_test {M : Type} [AddCommMonoid M] (F : (Pair → Col → Digit) → State Pair Col Digit → M)
    (dead : (J (σ s.verdicts).pair).Nonempty → ∀ δ, F δ (onFail s (σ s.verdicts)) = 0) :
    ∑ δ ∈ cell J s.fits, F δ (step σ (mix J δ Δ) s) =
      ∑ δ ∈ cell J (stepOff J σ Δ s).fits, F δ (stepOff J σ Δ s) := by
  by_cases hp : (σ s.verdicts).pair ∈ s.marked
  · simp only [step_marked σ _ hp, off_marked J σ _ hp]
  by_cases ho : Fits J (σ s.verdicts) Δ s
  · rw [off_pass J σ hp ho, ← sum_filter_add_sum_filter_not _ fun δ =>
      ∀ c, mix J δ Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).pass c]
    refine (congrArg₂ (· + ·) ?_ (sum_eq_zero fun δ hδ => ?_)).trans (add_zero _)
    · exact sum_congr (by ext δ; rw [mem_filter, pass_iff J ho]) fun δ hδ => by
        rw [step_pass σ hp ((pass_iff J ho).2 hδ).2]
    · have := (mem_filter.1 hδ).2
      rw [step_fail σ hp this]
      by_cases e : (J (σ s.verdicts).pair).Nonempty
      · exact dead e δ
      · exact absurd ((pass_apart J e δ).2 ho) this
  · rw [off_fail J σ hp ho]
    exact sum_congr rfl fun δ hδ => by rw [step_fail σ hp fun h => ho (fits_of_pass J hδ h)]

end Glaze.Families

end
