import Quantum.Lift.Statement.BallInverse
/-! # The accepted bytes of a stream, and streams with other accepted bytes -/
noncomputable section
namespace Common.BallInverse
open Classical Finset Challenge
set_option linter.constructorNameAsVariable false

/-- The loop of SampleInBall with the accepted bytes given. -/
def shuffle (h : ℕ → Bool) : List (Fin 256) → (Fin 256 → ℤ) → List Byte → Fin 256 → ℤ
  | [], c, _ => c
  | i :: is, c, a => shuffle h is (swapIn i (a.headD 0) (h (i + τ - 256)) c) a.tail

theorem squeeze_gt {i j : Fin 256} (r : List Byte) (h : j > i) : squeezeLE i (j :: r) = squeezeLE i r := by
  simp [squeezeLE, h]
theorem squeeze_le {i j : Fin 256} (r : List Byte) (h : j ≤ i) : squeezeLE i (j :: r) = some (j, r) := by
  simp [squeezeLE, not_lt.2 h]

/-- The loop is the shuffle of the accepted bytes. -/
theorem sibLoop_eq (h : ℕ → Bool) (s : List Byte) : ∀ (is : List (Fin 256)) (c : Fin 256 → ℤ),
    sibLoop h is c s = (accepted is s).map (shuffle h is c) := by
  induction s with
  | nil => intro is c; cases is with
    | nil => rfl
    | cons i is => simp [sibLoop, accepted, squeezeLE]
  | cons j r ih => intro is c; cases is with
    | nil => rfl
    | cons i is =>
      by_cases hj : j ≤ i
      · rw [sibLoop_cons_stream, if_pos hj, accepted, squeeze_le r hj]
        simp only [Option.map_map]
        rw [ih is]
        rfl
      · have hj' : j > i := not_le.mp hj
        rw [sibLoop_cons_stream, if_neg hj, accepted, squeeze_gt r hj', ih (i :: is)]
        rfl

/-- Each accepted byte is at most its step. -/
theorem accepted_le (s : List Byte) : ∀ (is : List (Fin 256)) (a : List Byte), accepted is s = some a →
    List.Forall₂ (· ≤ ·) a is := by
  induction s with
  | nil => intro is a e; cases is with
    | nil => simp [accepted] at e; subst e; exact .nil
    | cons i is => simp [accepted, squeezeLE] at e
  | cons j r ih => intro is a e; cases is with
    | nil => simp [accepted] at e; subst e; exact .nil
    | cons i is =>
      by_cases hj : j ≤ i
      · rw [accepted, squeeze_le r hj] at e
        obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact .cons hj (ih is a' e')
      · rw [accepted, squeeze_gt r (not_le.mp hj)] at e
        exact ih (i :: is) a e

theorem accepted_length {s : List Byte} {is : List (Fin 256)} {a : List Byte} (e : accepted is s = some a) :
    a.length = is.length := (accepted_le s is a e).length_eq

/-- Other accepted bytes, each at most its step, change nothing else, and the old ones bring the stream back. -/
theorem refill_spec (s : List Byte) : ∀ (is : List (Fin 256)) (a b : List Byte), accepted is s = some a →
    List.Forall₂ (· ≤ ·) b is → accepted is (refill is s b) = some b ∧ refill is (refill is s b) a = s ∧
      (refill is s b).length = s.length := by
  induction s with
  | nil => intro is a b e hb; cases is with
    | nil => cases hb; simp [accepted] at e; subst e; exact ⟨rfl, rfl, rfl⟩
    | cons i is => simp [accepted, squeezeLE] at e
  | cons j r ih => intro is a b e hb; cases is with
    | nil => cases hb; simp [accepted] at e; subst e; exact ⟨rfl, rfl, rfl⟩
    | cons i is =>
      by_cases hj : j ≤ i
      · rw [accepted, squeeze_le r hj] at e
        obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e
        cases hb with
        | cons hb0 hb' =>
          rename_i b0 b'
          obtain ⟨h1, h2, h3⟩ := ih is a' b' e' hb'
          have n0 : ¬ b0 > i := not_lt.2 hb0
          have nj : ¬ j > i := not_lt.2 hj
          refine ⟨?_, ?_, ?_⟩
          · simp only [refill, nj, if_false, List.headD_cons, List.tail_cons]
            rw [accepted, squeeze_le _ hb0]; simp only [h1]; rfl
          · simp only [refill, nj, n0, if_false, List.headD_cons, List.tail_cons, h2]
          · simp only [refill, nj, if_false, List.length_cons, List.tail_cons, h3]
      · have hj' : j > i := not_le.mp hj
        rw [accepted, squeeze_gt r hj'] at e
        obtain ⟨h1, h2, h3⟩ := ih (i :: is) a b e hb
        refine ⟨?_, ?_, ?_⟩
        · simp only [refill, hj', if_true]
          rw [accepted, squeeze_gt _ hj']; exact h1
        · simp only [refill, hj', if_true, h2]
        · simp only [refill, hj', if_true, List.length_cons, h3]
end Common.BallInverse
