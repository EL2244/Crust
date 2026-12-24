import Cost.Proof.Table
open Cost
noncomputable section
namespace MoulinMajority.Counted.Forgery.Thin
open Classical Common Cost.Val Finset

/-- Below the path b, each part that is not 0 lies on the way to a cell that is not 0. -/
def Lean (b : List Bool) (T : Val) : Prop :=
  ∀ q, b <+: q → T.get q ≠ num 0 → ∃ k : Val, T.get k.path ≠ num 0 ∧ (q <+: k.path ∨ k.path <+: q)
theorem get_append : ∀ (p q : List Bool) (T : Val), T.get (p ++ q) = (T.get p).get q
  | [], _, _ => rfl | _ :: p, q, _ => get_append p q _
theorem get_num (n : ℕ) : ∀ {q : List Bool}, q ≠ [] → (num n).get q = num 0
  | b :: q, _ => by cases b <;> exact get_zero q
theorem lean_zero (b : List Bool) : Lean b (num 0) := fun q _ h => absurd (get_zero q) h
def Open (p : List Bool) : Prop := ∀ k : Val, k.path <+: p → k.path = p
theorem Open.step {p : List Bool} (h : Open p) (e : ∀ k : Val, k.path ≠ p) (c : Bool) : Open (p ++ [c]) := fun k u => by
  rcases List.prefix_concat_iff.1 u with u | u
  exacts [u, absurd (h k u) (e k)]
theorem pair_of {v : Val} {q : List Bool} (hq : q ≠ []) (h : v.get q ≠ num 0) : v = pair v.fst v.snd := by
  cases v with
  | num n => exact absurd (get_num n hq) h
  | pair a c => rfl
variable {b : List Bool} {T T' : Val}
theorem same_under (h : Lean b T) (h' : Lean b T') : ∀ (n : ℕ) (p : List Bool), (T.get p).size + (T'.get p).size ≤ n → b <+: p → Open p →
    (∀ k : Val, p <+: k.path → T.get k.path = T'.get k.path) → T.get p = T'.get p := by
  intro n
  induction n with
  | zero => intro p hn; cases e : T.get p <;> simp [e, Val.size] at hn
  | succ n ih =>
    intro p hn hb ho H
    by_cases e : ∃ k : Val, k.path = p
    · obtain ⟨k, rfl⟩ := e; exact H k List.prefix_rfl
    rw [not_exists] at e
    have deep {U : Val} (hU : Lean b U) (z : U.get p ≠ num 0) : ∃ k : Val, ∃ q ≠ [], p ++ q = k.path ∧ U.get k.path ≠ num 0 := by
      obtain ⟨k, h1, ⟨q, h2⟩ | h2⟩ := hU p hb z
      · exact ⟨k, q, fun c => e k (by rw [← h2, c, List.append_nil]), h2, h1⟩
      · exact absurd (ho k h2) (e k)
    have both : T.get p ≠ num 0 ∨ T'.get p ≠ num 0 → T.get p = pair (T.get p).fst (T.get p).snd ∧
        T'.get p = pair (T'.get p).fst (T'.get p).snd := by
      rintro (z | z)
      · obtain ⟨k, q, hq, e1, z⟩ := deep h z
        have z' := z; rw [H k ⟨q, e1⟩] at z'
        rw [← e1, get_append] at z z'; exact ⟨pair_of hq z, pair_of hq z'⟩
      · obtain ⟨k, q, hq, e1, z⟩ := deep h' z
        have z' := z; rw [← H k ⟨q, e1⟩] at z'
        rw [← e1, get_append] at z z'; exact ⟨pair_of hq z', pair_of hq z⟩
    by_cases z : T.get p = num 0 ∧ T'.get p = num 0
    · rw [z.1, z.2]
    obtain ⟨e1, e2⟩ := both (not_and_or.1 z)
    have s1 := congrArg Val.size e1; have s2 := congrArg Val.size e2
    simp only [Val.size] at s1 s2
    have part (c : Bool) : (T.get p).get [c] = (T'.get p).get [c] := by
      rw [← get_append, ← get_append]
      refine ih _ ?_ (hb.trans (List.prefix_append _ _)) (ho.step e c) fun k u => H k ((List.prefix_append _ _).trans u)
      rw [get_append, get_append]; cases c <;> simp only [Val.get, Bool.false_eq_true, if_false, if_true] <;> omega
    rw [e1, e2]; exact congrArg₂ pair (part false) (part true)
theorem length_path : ∀ k : Val, k.path.length ≤ 2 * k.size
  | .num n => by simp [Val.path, Val.size, List.length_flatMap, Nat.size_eq_bits_len]; omega
  | .pair a c => by have := length_path a; have := length_path c; simp [Val.path, Val.size]; omega
theorem open_nil : Open [] := fun _ h => List.prefix_nil.1 h
end MoulinMajority.Counted.Forgery.Thin
