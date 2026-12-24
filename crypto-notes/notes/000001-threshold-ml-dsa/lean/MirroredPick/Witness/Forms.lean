import MirroredPick.Proof.Forms
/-! # Controls on the forms

Each control changes one device of the forms, and the count of squares then gives a wrong verdict on some `τ` and `b`. -/
noncomputable section
namespace MirroredPick.Witness
open Classical

/-- For each `τ` and `b` on `m` bits, the count of squares among the forms `F τ` is odd exactly if `b > τ`. -/
def Compares (m : ℕ) (F : ℕ → List (ℕ → ℤ)) : Prop :=
  ∀ τ < 2 ^ m, ∀ b < 2 ^ m, Odd ((F τ).countP fun f => IsSquare (f b : ZMod P)) ↔ τ < b

/-- The forms in which each group passes `e = 1` up, so that the form above always tests `>`. -/
def keptUp (m τ : ℕ) : List ℕ → ℕ → List (ℕ → ℤ)
  | [], l => [fun b => topForm (τ / 2 ^ l + 1) (b / 2 ^ l)]
  | k :: ks, l => (groupForm N m τ l k 1).1 :: keptUp m τ ks (l + k)

theorem count_two {f g : ℕ → ℤ} {b : ℕ} {s s' : Bool} (h : has (f b) s = true ∧ has (g b) s' = true) :
    ([f, g].countP fun F => IsSquare (F b : ZMod P)) = s.toNat + s'.toNat := by
  have h1 := (has_spec h.1).2
  have h2 := (has_spec h.2).2
  cases s <;> cases s' <;> simp_all

/-- The forms, with no change, compare on twelve bits, in the groups 8 and 4. -/
theorem forms_compare : Compares 12 fun τ => formsUp N 12 τ [4] 0 1 := fun τ hτ b hb => by
  simpa [Nat.succ_le_iff] using (formsUp_spec hτ hb [4] 0 1 (by decide) le_rfl).2

/-- Control: with the place raised or lowered by one, the forms on twelve bits do not compare. -/
theorem place_needed : (¬ Compares 12 fun τ => formsUp (N + 1) 12 τ [4] 0 1) ∧
    ¬ Compares 12 fun τ => formsUp (N - 1) 12 τ [4] 0 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have c := h 0 (by norm_num) 1 (by norm_num)
    simp only [formsUp] at c
    rw [count_two (s := true) (s' := true) (by decide +kernel)] at c
    revert c; decide
  · have c := h 0 (by norm_num) 0 (by norm_num)
    simp only [formsUp] at c
    rw [count_two (s := false) (s' := true) (by decide +kernel)] at c
    revert c; decide

/-- Control: if the choice of `>` or `≥` does not follow the lower group, the forms on twelve bits do not compare. -/
theorem choice_needed : ¬ Compares 12 fun τ => keptUp 12 τ [4] 0 := fun h => by
  have c := h 0 (by norm_num) 0 (by norm_num)
  simp only [keptUp] at c
  rw [count_two (s := true) (s' := false) (by decide +kernel)] at c
  revert c; decide

/-- Control: with a second group of five bits, a form takes the value `N + 3`, outside the run, and the forms on thirteen
bits do not compare. -/
theorem width_needed : (groupForm N 13 8 0 5 1).1 0 = N + 3 ∧ ¬ Compares 13 fun τ => formsUp N 13 τ [5] 0 1 := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have c := h 8 (by norm_num) 0 (by norm_num)
  simp only [formsUp] at c
  rw [count_two (s := false) (s' := true) (by decide +kernel)] at c
  revert c; decide

end MirroredPick.Witness
