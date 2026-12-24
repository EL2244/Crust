import Refine.Frazil.Statement.Tables
/-! # Counters in the tables of `frazil`

The groups of an index and the alias rule are loops on a counter. No counter ends its loop early at the values the statements give. -/
namespace Refine.Frazil.Tables

/-- **Groups.** From a first size of 1 or more, each count from the number of bits on gives the same groups. -/
theorem sizes_same : ∀ n m left size : ℕ, 0 < size → left ≤ n → left ≤ m → sizes n left size = sizes m left size
  | n, m, 0, _, _, _, _ => by cases n <;> cases m <;> rfl
  | n + 1, m + 1, left + 1, size, h, hn, hm => by
    simp only [sizes, Nat.succ_ne_zero, if_false]
    rw [sizes_same n m _ _ (by omega) (by omega) (by omega)]

/-- The masses, the cells under the full mass, the other cells, the thresholds and the aliases. -/
abbrev Turn := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
/-- One turn of the alias rule. -/
def turn (n : ℕ) (s : Turn) : Turn := match s.2.1.getLast?, s.2.2.1.getLast? with
  | some a, some b =>
    let m := s.1.set b (s.1[b]! - (2 ^ n - s.1[a]!))
    let small := s.2.1.dropLast; let large := s.2.2.1.dropLast
    (m, if m[b]! < 2 ^ n then small ++ [b] else small, if m[b]! < 2 ^ n then large else large ++ [b],
      s.2.2.2.1.set a s.1[a]!, s.2.2.2.2.set a b)
  | _, _ => s
/-- The alias table after k turns. -/
def aliasAfter (k : ℕ) (masses : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  let idx := List.range masses.length
  let r := (turn n)^[k] (masses, idx.filter (masses[·]! < 2 ^ n), idx.filter (2 ^ n ≤ masses[·]!), List.replicate masses.length 0, idx)
  r.2.2.2.1.zip r.2.2.2.2
theorem turn_cases (n : ℕ) (s : Turn) : turn n s = s ∨ (turn n s).2.1.length + (turn n s).2.2.1.length < s.2.1.length + s.2.2.1.length := by
  unfold turn
  split
  · rename_i a b ha hb
    have := List.length_pos_iff.2 (show s.2.1 ≠ [] by rintro e; simp [e] at ha)
    have := List.length_pos_iff.2 (show s.2.2.1 ≠ [] by rintro e; simp [e] at hb)
    right; dsimp only; split_ifs <;> simp <;> omega
  · exact .inl rfl
theorem turns_same (n : ℕ) : ∀ (j k : ℕ) (s : Turn), s.2.1.length + s.2.2.1.length ≤ j → (turn n)^[j + k] s = (turn n)^[j] s := by
  intro j k
  induction j with
  | zero => intro s h; rcases turn_cases n s with e | e; exacts [Function.iterate_fixed e _, by omega]
  | succ j ih =>
    intro s h
    rcases turn_cases n s with e | e
    · rw [Function.iterate_fixed e, Function.iterate_fixed e]
    · rw [Nat.add_right_comm, Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih _ (by omega)
theorem foldl_turns {α β : Type} (f : α → α) (l : List β) (s : α) : l.foldl (fun s _ => f s) s = f^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _
/-- **The alias rule.** Each number of turns from the number of cells on gives the table `aliasOf`. -/
theorem aliasOf_same (masses : List ℕ) (n k : ℕ) : aliasOf masses n = aliasAfter (masses.length + k) masses n := by
  unfold aliasAfter
  dsimp only
  rw [turns_same]
  · have := foldl_turns (turn n) (List.range masses.length) (masses, (List.range masses.length).filter (masses[·]! < 2 ^ n),
      (List.range masses.length).filter (2 ^ n ≤ masses[·]!), List.replicate masses.length 0, List.range masses.length)
    rw [List.length_range] at this
    rw [← this]; rfl
  · have := List.length_eq_length_filter_add (l := List.range masses.length) (fun i => decide (masses[i]! < 2 ^ n))
    have e : ((List.range masses.length).filter fun i => decide (2 ^ n ≤ masses[i]!)) = (List.range masses.length).filter fun i => !decide (masses[i]! < 2 ^ n) :=
      List.filter_congr fun i _ => by rw [← decide_not]; exact decide_eq_decide.2 not_lt.symm
    dsimp only
    rw [e]; rw [List.length_range] at this; omega
end Refine.Frazil.Tables
