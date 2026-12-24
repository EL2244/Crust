import LargeFew.Statement.Steps

/-! # The number of a coin names it -/
namespace LargeFew
open Finset

theorem Request.bitsOf_inj {n : ℕ} {S S' : Finset (Fin n)} (h : Request.bitsOf S = Request.bitsOf S') : S = S' := by
  have e (S : Finset (Fin n)) : Request.bitsOf S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by rw [sum_map]; rfl
  rw [e, e] at h
  exact map_injective _ (geomSum_injective le_rfl h)
theorem marked_inj : ∀ {l l' : List ℕ}, (l.flatMap fun n => Nat.digits 2 n ++ [2]) = (l'.flatMap fun n => Nat.digits 2 n ++ [2]) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    have cut (a : ℕ) (r : List ℕ) : (Nat.digits 2 a ++ [2] ++ r).takeWhile (· ≠ 2) = Nat.digits 2 a := by
      rw [List.append_assoc, List.takeWhile_append_of_pos fun d hd => by simpa using (Nat.digits_lt_base one_lt_two hd).ne]; simp
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have e : a = b := by
      have := congrArg (List.takeWhile (· ≠ 2)) h
      rw [cut, cut] at this
      exact (Nat.ofDigits_digits 2 a).symm.trans ((congrArg (Nat.ofDigits 2) this).trans (Nat.ofDigits_digits 2 b))
    subst e
    rw [marked_inj (List.append_cancel_left h)]
theorem marked_digits (l : List ℕ) : Nat.digits 3 (Nat.ofDigits 3 (l.flatMap fun n => Nat.digits 2 n ++ [2])) = l.flatMap fun n => Nat.digits 2 n ++ [2] := by
  refine Nat.digits_ofDigits 3 (by norm_num) _ (fun d hd => ?_) fun ne => ?_
  · obtain ⟨n, -, hd⟩ := List.mem_flatMap.1 hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (Nat.digits_lt_base one_lt_two hd).trans (by norm_num)
    · rw [List.mem_singleton.1 hd]; norm_num
  · rcases List.eq_nil_or_concat l with rfl | ⟨l, a, rfl⟩
    · exact (ne rfl).elim
    · simp [List.flatMap_append]
theorem code_injective {p : Profile} {n n' : Coin p} (h : n.1.code n.2 = n'.1.code n'.2) : n = n' := by
  have := congrArg (Nat.digits 3) h
  simp only [Request.code, marked_digits] at this
  have := marked_inj this
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩ := n
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩ := n'
  simp only [List.cons.injEq] at this
  obtain ⟨rfl, rfl, rfl, rfl, a, b, c, d, e, f⟩ := this
  cases Request.bitsOf_inj a; cases Request.bitsOf_inj b; cases Request.bitsOf_inj c; cases Request.bitsOf_inj d
  cases map_injective _ (Request.bitsOf_inj e); cases List.ofFn_injective f
  rfl

end LargeFew
