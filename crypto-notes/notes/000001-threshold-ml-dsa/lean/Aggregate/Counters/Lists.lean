import Aggregate.Decoder.Statement.Coordinates
import Aggregate.Honest.Statement.MessageValue
import Aggregate.Statement.QuantumSteps
import Aggregate.Circuit.Statement.Fidelity.Fold
/-! # Counters on lists

Four recursions cut or sort a list while keeping a counter. With the values their callers pass, the list runs out first. -/
namespace Aggregate.Counters

theorem sums_length {K : Type} [Zero K] [Add K] : ∀ p : List K, (Decode.sums p).length = p.length
  | [] => rfl
  | _ :: p => by simp [Decode.sums, sums_length p]

/-- Each count of divisions from the length of the list on gives the same two lists. -/
theorem halves_same {K : Type} [Zero K] [Add K] : ∀ (n m : ℕ) (p : List K), p.length ≤ n → p.length ≤ m →
    Decode.halves n p = Decode.halves m p
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, h, _ | _, 0, _ :: _, _, h => by simp at h
  | n + 1, m + 1, a :: p, h, h' => by
    have l : (Decode.sums p).tail.length ≤ p.length := by simp [sums_length]
    simp only [Decode.halves]
    rw [halves_same n m _ (by simp at h; omega) (by simp at h'; omega)]

/-- Each count of words from the number of bytes on gives the same words. -/
theorem words_same : ∀ (n m : ℕ) (l : List (Fin 256)), l.length ≤ n → l.length ≤ m →
    Honest.Value.chunks n l = Honest.Value.chunks m l
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, h, _ | _, 0, _ :: _, _, h => by simp at h
  | n + 1, m + 1, b :: l, h, h' => by
    simp only [Honest.Value.chunks]
    rw [words_same n m _ (by simp at h ⊢; omega) (by simp at h' ⊢; omega)]

/-- Each count `f` of pieces of `n` entries with room for the list, `l.length ≤ n * f`, gives the same pieces. -/
theorem pieces_same {α : Type} (n : ℕ) : ∀ (f g : ℕ) (l : List α), l.length ≤ n * f → l.length ≤ n * g →
    Iop.Fidelity.chunks n f l = Iop.Fidelity.chunks n g l
  | f, g, [], _, _ => by cases f <;> cases g <;> rfl
  | 0, _, _ :: _, h, _ | _, 0, _ :: _, _, h => by simp at h
  | f + 1, g + 1, a :: l, h, h' => by
    simp only [Iop.Fidelity.chunks]
    rw [pieces_same n f g _ (by rw [List.length_drop, Nat.mul_succ] at *; omega) (by rw [List.length_drop, Nat.mul_succ] at *; omega)]

section Tables
open Iop.Fidelity
variable {R : Type} [Add R] [Mul R] (O : Ops R)
omit [Add R] [Mul R] in
theorem seq_all {ι α : Type} (f : ι → M R α) (P : α → Prop) : ∀ (l : List ι), (∀ i ∈ l, ∀ s, P (f i s).1) → ∀ s,
    (seq f l s).1.length = l.length ∧ ∀ a ∈ (seq f l s).1, P a
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | i :: l, h, s => by
    obtain ⟨a, b⟩ := seq_all f P l (fun j hj => h j (List.mem_cons_of_mem _ hj)) (f i s).2
    exact ⟨congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h i List.mem_cons_self s, b⟩⟩
theorem each_length {ι α : Type} (l : List ι) (f : ι → M R α) (s) : (each O l f s).1.length = l.length :=
  (seq_all (fun i => do flush O; f i) (fun _ => True) l (fun _ _ _ => trivial) s).1
theorem halves_ne (m cut hc) (r : List (Lc R)) (s) : (halves O m cut hc r s).1 ≠ [] := by
  rcases r with _ | ⟨x, _ | ⟨z, _ | ⟨w, t⟩⟩⟩ <;> rw [halves]
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _
  · exact List.ne_nil_of_length_pos (lt_of_lt_of_eq (by simp) (each_length O _ _ _).symm)
omit [Add R] [Mul R] in
theorem turns_ne {ι α : Type} (f : List α → ι → M R (List α)) (h : ∀ t i s, t ≠ [] → (f t i s).1 ≠ []) :
    ∀ (l : List ι) (t : List α) (s), t ≠ [] → (turns f l t s).1 ≠ []
  | [], _, _, e => e
  | i :: l, t, s, e => turns_ne f h l _ _ (h t i s e)
theorem tensor_ne {x : List (Lc R × Lc R)} (h : x ≠ []) (s) : (tensor O x s).1 ≠ [] := by
  obtain ⟨f, r, rfl⟩ := List.exists_cons_of_ne_nil h
  exact turns_ne _ (fun t _ s e => List.ne_nil_of_length_pos (lt_of_lt_of_eq (by simpa using List.length_pos_iff.2 e) (each_length O _ _ _).symm))
    r _ s (List.cons_ne_nil _ _)
theorem piece_ne {α : Type} : ∀ (f : ℕ) (l : List α), ∀ x ∈ chunks 4 f l, x ≠ []
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | f + 1, a :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    exacts [List.cons_ne_nil _ _, piece_ne f _ x h]

/-- The counts that the circuits pass never drop an entry. Pieces of positive length are counted by the length of the list. A claim
with at most `a` coordinates is cut in fours with the count `a + 1`. The tables whose lengths set the pieces of a contraction are
not empty. -/
theorem pieces_whole :
    (∀ (α : Type) n (l : List α) k, 0 < n → chunks n (l.length + k) l = chunks n l.length l) ∧
    (∀ a (c : Claim R) k, c.1.length ≤ a → chunks 4 (a + 1 + k) (Fold.asList c) = chunks 4 (a + 1) (Fold.asList c)) ∧
    (∀ p s, ∀ t ∈ (eqTabs O p s).1, 0 < t.length) ∧
    ∀ (l : List (Lc R × Lc R)) s, ∀ t ∈ (seq (tensor O) (chunks 4 l.length l) s).1, 0 < t.length :=
  ⟨fun _ n l k h => pieces_same n _ _ l (by nlinarith) (by nlinarith),
    fun a c k h => pieces_same 4 _ _ _ (by simp [Fold.asList]; omega) (by simp [Fold.asList]; omega),
    fun _ s => (seq_all _ (fun t => 0 < List.length t) _ (fun _ _ s => List.length_pos_iff.2 (halves_ne O _ _ _ _ s)) s).2,
    fun _ s => (seq_all _ (fun t => 0 < List.length t) _ (fun x h s => List.length_pos_iff.2 (tensor_ne O (piece_ne _ _ x h) s)) s).2⟩
end Tables

variable {C : Type} [LinearOrder C]
theorem sort_short : ∀ (h : ℕ) (l : List C), l.length ≤ 1 → Quantum.Steps.sort h l = (l, 0)
  | 0, _, _ => rfl
  | h + 1, l, hl => by
    have e : l.length / 2 = 0 := by omega
    simp only [Quantum.Steps.sort, e, List.take_zero, List.drop_zero, sort_short h [] (by simp), sort_short h l hl, Quantum.Steps.merge]

theorem sort_room : ∀ (h k : ℕ) (l : List C), l.length ≤ 2 ^ h → l.length ≤ 2 ^ k → Quantum.Steps.sort h l = Quantum.Steps.sort k l
  | 0, k, l, a, _ => by rw [sort_short 0 l a, sort_short k l a]
  | h, 0, l, _, a => by rw [sort_short 0 l a, sort_short h l a]
  | h + 1, k + 1, l, a, b => by
    rw [pow_succ] at a b
    simp only [Quantum.Steps.sort]
    rw [sort_room h k (l.take _) (by simp; omega) (by simp; omega), sort_room h k (l.drop _) (by simp; omega) (by simp; omega)]

/-- Each number of rounds of merging from the one that a pass gives on yields the same list and the same number of comparisons. -/
theorem sort_same (l : List C) (k : ℕ) :
    Quantum.Steps.sort (Nat.clog 2 l.length + k) l = Quantum.Steps.sort (Nat.clog 2 l.length) l :=
  have a := Nat.le_pow_clog (b := 2) (by norm_num) l.length
  sort_room _ _ l (a.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) a
end Aggregate.Counters
