import NistP.Read.Copy.ReadC
/-! # Two recursions of the parser under `reading` do not depend on their bounds -/
namespace PQ.Witness.Counts
open NistP.Read NistP.Read.NistP.Edge.C

/-- Any number above `n` gives the same digits. -/
theorem decimal_eq {j k n l} (hj : n < j) (hk : n < k) : decimal j n l = decimal k n l := by
  induction j generalizing k n l with
  | zero => omega
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [decimal]
    cases h : Nat.blt n 10
    · have : ¬n < 10 := fun c => Bool.false_ne_true (h.symm.trans (Nat.blt_eq ▸ c))
      exact ih (by omega) (by omega)
    · rfl

/-- Any number from the length on gives the same sequence. -/
theorem go_eq {j k l} (hj : l.length ≤ j) (hk : l.length ≤ k) : seqs.go j l = seqs.go k l := by
  induction j generalizing k l with
  | zero => cases l with
    | nil => simp only [seqs.go]
    | cons => cases hj
  | succ j ih =>
    match l, k with
    | [], _ | [_], _ => simp only [seqs.go]
    | _ :: _ :: _, 0 => cases hk
    | a :: b :: r, k + 1 =>
      simp only [List.length_cons] at hj hk
      simp only [seqs.go]
      split
      · rw [ih (by simp only [List.length_cons]; omega) (k := k) (by simp only [List.length_cons]; omega)]
      · rw [ih (k := k) (by simp only [List.length_take, List.length_cons]; omega) (by simp only [List.length_take, List.length_cons]; omega),
          ih (k := k) (by simp only [List.length_drop, List.length_cons]; omega) (by simp only [List.length_drop, List.length_cons]; omega)]

theorem digits {k n} (h : n < k) : digitsOf n = .ofList (decimal k n []) := by
  rw [digitsOf, decimal_eq (Nat.lt_succ_self n) h]

theorem sequences {k l} (h : l.length ≤ k) : seqs l = seqs.go k (l.filter (· != .unset)) :=
  go_eq (Nat.le_refl _) (Nat.le_trans (List.length_filter_le ..) h)

end PQ.Witness.Counts
