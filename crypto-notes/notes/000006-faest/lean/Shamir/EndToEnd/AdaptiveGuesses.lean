import Shamir.Spec.AdaptiveGame
import Faest.Proof.AvgEnum
/-! The list of guesses. -/
namespace Faest.Shamir.E2E.Adaptive
open List (range finRange)
variable {α : Type}

theorem mem_sublists {l s : List α} : s ∈ sublists l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [sublists]
  | cons a l ih => simp only [sublists, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]; grind

theorem mem_guesses {n t} {s : List (Fin n)} : s ∈ guesses n t ↔ s.Sublist (finRange n) ∧ s.length < t := by
  simp [guesses, mem_sublists]

def below (n t : Nat) : Nat := ((range t).map (binomial n)).sum

theorem below_succ (n t) : below n (t + 1) = below n t + binomial n t := by simp [below, List.range_succ]

theorem below_step (n t) : below (n + 1) (t + 1) = below n (t + 1) + below n t := by
  induction t with
  | zero => cases n <;> rfl
  | succ t ih => rw [below_succ, ih, below_succ n (t + 1), below_succ n t, binomial]; omega

theorem below_zero (t) : below 0 (t + 1) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [below_succ, ih]; rfl

theorem count (l : List α) (t) : ((sublists l).filter (·.length < t)).length = below l.length t := by
  induction l generalizing t with
  | nil => cases t with
    | zero => rfl
    | succ t => simp [sublists, below_zero]
  | cons a l ih => cases t with
    | zero => simp [below]
    | succ t =>
      rw [sublists, List.filter_append, List.length_append, List.filter_map, List.length_map, ih, List.length_cons, below_step, ← ih t]
      congr 3; funext s; simp

/-- A row of Pascal's triangle. -/
def row : Nat → List Nat | 0 => [1] | n + 1 => List.zipWith (· + ·) (0 :: row n) (row n ++ [0])

theorem row_length (n) : (row n).length = n + 1 := by induction n <;> simp [row, *]

theorem row_eq (n k) : (row n).getD k 0 = binomial n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [row, binomial]
  | succ n ih =>
    have len := row_length n
    cases k with
    | zero =>
      have := ih 0
      cases e : row n <;> simp_all [row, binomial]
    | succ k =>
      rw [binomial, ← ih, ← ih, row]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_cons_succ, List.getElem?_append]
      by_cases a : k + 1 < n + 1
      · simp [len, a, show k < n + 1 by omega]
      · by_cases b : k = n
        · simp [len, b]
        · simp [len, a, show n + 1 ≤ k by omega]

theorem guessCount : GuessCount := by
  have e (n t) : (guesses n t).length = below n t := by rw [guesses, count, List.length_finRange]
  refine ⟨e, ?_, ?_⟩ <;> rw [e, below, ← funext (row_eq _)] <;> decide +kernel

theorem overGuesses_eq (G f) : overGuesses G f = lsum (guesses G.n G.t) f := by
  unfold overGuesses; induction guesses G.n G.t <;> simp [lsum, *]

theorem overGuesses_mono {G : Group} {f f' : List G.Party → Rat} (h : ∀ c ∈ guesses G.n G.t, f c ≤ f' c) : overGuesses G f ≤ overGuesses G f' := by
  rw [overGuesses_eq, overGuesses_eq]; exact lsum_mono h

theorem ind_guesses {G : Group} {c : List G.Party} (h : c ∈ guesses G.n G.t) (P : Prop) :
    ind P ≤ lsum (guesses G.n G.t) fun g => ind (c = g ∧ P) :=
  Rat.le_trans (ind_mono fun p => ⟨rfl, p⟩) (le_lsum_of_mem (f := fun g => ind (c = g ∧ P)) (fun _ _ => ind_nonneg _) h)

end Faest.Shamir.E2E.Adaptive
