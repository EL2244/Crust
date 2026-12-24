import NistP.Protocol.Steps

/-!
# When a list of steps meets an exceptional addition

Horner's rule over a list of steps adds each operand to an accumulator. An incomplete addition fails if the two
are equal or opposite. This file names these cases; `NistP.Protocol.Decides` shows that loops of Jacobian or tangent
formulas that add the operands one by one give up in no other case.
-/
namespace NistP.Vartime
open Finset
variable {A : Type*} [AddCommGroup A]

/-- The accumulator just before the addition of step `i`: the operands of the later entries of the list, each doubled
for the difference of the positions. -/
def accBefore (P : ℕ → A) (steps : List PosStep) (i : ℕ) : A :=
  ∑ j ∈ Ioo i steps.length, (2 : ℤ) ^ ((steps.getD j default).pos - (steps.getD i default).pos) •
    (steps.getD j default).operand P

/-- Some operand is added to an accumulator that is equal or opposite to it. The last entry of the list is
not added: it is the first value of the accumulator. -/
def Exceptional (P : ℕ → A) (steps : List PosStep) : Prop :=
  ∃ i, i + 1 < steps.length ∧ (accBefore P steps i = (steps.getD i default).operand P ∨
    accBefore P steps i = -(steps.getD i default).operand P)

/-- What else can fail if two neighbours of one position are added to each other first: they are equal or opposite,
or their sum is equal or opposite to the accumulator. -/
def ExceptionalPair (P : ℕ → A) (steps : List PosStep) : Prop :=
  ∃ i, i + 1 < steps.length ∧ (steps.getD i default).pos = (steps.getD (i + 1) default).pos ∧
    let T := (steps.getD i default).operand P
    let U := (steps.getD (i + 1) default).operand P
    T = U ∨ T = -U ∨ accBefore P steps (i + 1) = T + U ∨ accBefore P steps (i + 1) = -(T + U)

theorem pos_le_of_rising : ∀ {l : List PosStep}, rising l → ∀ {i j}, i ≤ j → j < l.length →
    (l.getD i default).pos ≤ (l.getD j default).pos := by
  have one : ∀ {l : List PosStep}, rising l → ∀ i, i + 1 < l.length →
      (l.getD i default).pos ≤ (l.getD (i + 1) default).pos := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b r =>
        intro h i hi
        simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
        cases i with
        | zero => exact h.1
        | succ i => exact ih h.2 i (by simpa using hi)
  intro l h i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (one h j hj)

theorem accBefore_last (P : ℕ → A) (steps : List PosStep) : accBefore P steps (steps.length - 1) = 0 :=
  sum_eq_zero fun j hj => by have := mem_Ioo.1 hj; omega

/-- The recursion of Horner's rule. -/
theorem accBefore_succ (P : ℕ → A) {steps : List PosStep} (h : rising steps) {i : ℕ}
    (hi : i + 1 < steps.length) : accBefore P steps i = (2 : ℤ) ^ stepGap steps i •
      (accBefore P steps (i + 1) + (steps.getD (i + 1) default).operand P) := by
  have e : Ioo i steps.length = insert (i + 1) (Ioo (i + 1) steps.length) := by
    ext j; simp only [mem_Ioo, mem_insert]; omega
  rw [accBefore, e, sum_insert (by simp), smul_add, add_comm, accBefore, smul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Ioo.1 hj
  have h1 := pos_le_of_rising h (show i ≤ i + 1 by omega) hi
  have h2 := pos_le_of_rising h hj.1.le hj.2
  rw [smul_smul, ← pow_add, stepGap]
  congr 2; omega

/-- `2 · 1` meets the operand `2`, while `2 · 1 + 3` is an ordinary addition. -/
example : Exceptional (fun t => (t + 1 : ℤ)) [⟨0, 1, 0, false⟩, ⟨1, 0, 0, false⟩] ∧
    ¬ Exceptional (fun t => (t + 1 : ℤ)) [⟨0, 2, 0, false⟩, ⟨1, 0, 0, false⟩] := by
  refine ⟨⟨0, by decide, .inl (by decide)⟩, ?_⟩
  rintro ⟨i, hi, h⟩
  obtain rfl : i = 0 := by simpa using hi
  revert h; decide

end NistP.Vartime
