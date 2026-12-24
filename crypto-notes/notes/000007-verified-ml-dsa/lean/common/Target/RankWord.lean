import Target.Rank
import Basic.Numbers
import Mathlib.Data.Nat.Choose.Basic
/-! A numbering of the words of a given weight. -/
namespace MlDsa.Target

/-- The number of words of length n over 0, 1, 2 with w entries that are not 0. -/
def count (n : Nat) : Nat → Nat
  | 0 => 1
  | w + 1 => count n w * 2 * (n - w) / (w + 1)
/-- Words that begin with 0 come first, then those with 1, then those with 2. -/
def rankWord : List (Fin 3) → Nat
  | [] => 0
  | a :: l => let w := l.countP (· ≠ 0)
    (if a = 0 then 0 else count l.length (w + 1)) + (if a = 2 then count l.length w else 0) + rankWord l
def word : Nat → Nat → Nat → List (Fin 3)
  | 0, _, _ => []
  | n + 1, 0, i => 0 :: word n 0 i
  | n + 1, w + 1, i => if i < count n (w + 1) then 0 :: word n (w + 1) i else
    let j := i - count n (w + 1)
    if j < count n w then 1 :: word n w j else 2 :: word n w (j - count n w)
theorem count_eq (n w : Nat) : count n w = n.choose w * 2 ^ w := by
  induction w with
  | zero => simp [count]
  | succ w ih =>
    rw [count, ih, Nat.div_eq_of_eq_mul_left (Nat.succ_pos w)]
    have := Nat.choose_succ_right_eq n w
    grind
theorem count_succ (n w : Nat) : count (n + 1) (w + 1) = count n (w + 1) + count n w + count n w := by
  simp only [count_eq, Nat.choose_succ_succ', Nat.pow_succ]; grind
theorem rankWord_spec (l : List (Fin 3)) :
    rankWord l < count l.length (l.countP (· ≠ 0)) ∧ word l.length (l.countP (· ≠ 0)) (rankWord l) = l := by
  induction l with
  | nil => exact ⟨Nat.one_pos, rfl⟩
  | cons a l ih =>
    have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rw [List.length_cons, List.countP_cons, rankWord]
    generalize l.countP (· ≠ 0) = w at ih
    obtain ⟨h1, h2⟩ := ih
    rcases this with rfl | rfl | rfl
    · cases w with
      | zero => exact ⟨by simpa [count] using h1, by simpa [word] using h2⟩
      | succ w => simp [word, count_succ, h1, h2]; omega
    · simp [word, count_succ, h1, h2]; omega
    · simp [word, count_succ, Nat.add_assoc, h1, h2, Nat.not_lt.2 (Nat.le_add_right ..)]
theorem word_spec {n w i : Nat} (h : i < count n w) :
    (word n w i).length = n ∧ (word n w i).countP (· ≠ 0) = w ∧ rankWord (word n w i) = i := by
  induction n generalizing w i with
  | zero => cases w <;> simp_all [word, count_eq, rankWord]
  | succ n ih =>
    cases w with
    | zero => have := ih (w := 0) h; rw [word, rankWord, List.countP_cons_of_neg (by decide), List.length_cons]; simpa using this
    | succ w =>
      rw [count_succ] at h
      rw [word]
      split
      · next a => have := ih a; simp_all [rankWord]
      · dsimp only
        split
        · next a => have := ih a; simp_all [rankWord]
        · have := ih (w := w) (i := i - count n (w + 1) - count n w) (by omega)
          simp_all [rankWord]; omega
theorem map_getD {n : Nat} {l : List (Fin 3)} (h : l.length = n) : (List.finRange n).map (fun j : Fin n => l.getD j 0) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]
/-- The vectors of length n and weight w. -/
@[reducible] def weighted (n w : Nat) (h : 0 < count n w) : Ranked {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w} where
  total := count n w
  rank c := rankWord ((List.finRange n).map c.1)
  unrank i := let l := word n w (i % count n w)
    ⟨fun j => l.getD j 0, by
      have := word_spec (Nat.mod_lt i h)
      conv => rhs; rw [← this.2.1, ← map_getD this.1, List.countP_map]
      rfl⟩
  rank_lt c := by
    have := (rankWord_spec ((List.finRange n).map c.1)).1
    rwa [List.length_map, List.length_finRange, List.countP_map, show List.countP ((fun x => decide (x ≠ 0)) ∘ c.1) _ = w from c.2] at this
  unrank_rank c := Subtype.ext (funext fun j => by
    have := rankWord_spec ((List.finRange n).map c.1)
    rw [List.length_map, List.length_finRange, List.countP_map, show List.countP ((fun x => decide (x ≠ 0)) ∘ c.1) _ = w from c.2] at this
    simp only [Nat.mod_eq_of_lt this.1, this.2]
    simp)
  rank_unrank i hi := by
    have := word_spec hi
    simp only [Nat.mod_eq_of_lt hi, map_getD this.1, this.2.2]
end MlDsa.Target
