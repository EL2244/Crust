import Refine.Flat.Proof.Model.Rounds
import Refine.Flat.Proof.Held
import Aggregate.Flat.Statement.DigestRounds
/-! # The rounds over the primes -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Tape
open Aggregate.Flat (Ext F G six four ringRounds drawn drawnStep after)

variable {g : Cell Srt → Val} {A A' B : Type} {P Q : Tx → Prop} {R : A' → B → Prop} {ss : List Step} {gs : List ℕ}
  {last : A → Act B}

/-- The reading of n words as they stand. -/
abbrev raw (n : ℕ) : Decode (Fin n → Word) := Decode.pi n Decode.word
theorem rd_raw (n : ℕ) (f : ℕ → Word) : rd (raw n) f = fun i : Fin n => f i := funext fun i => congrArg f (by simp [Decode.word])
theorem tr_readOf {E : Type} (X : Ext E) (h : 1 ≤ X.reads) :
    Tr g P Fr (fun x y => x = X.read y) ((tapeOne g).readOf X) (recv (raw X.reads)) :=
  Tr.value (d := raw X.reads) (tr_words _ (Nat.mul_one _).symm (h.trans (Nat.mul_one _).ge)) fun w => by rw [rd_raw]; rfl
theorem tr_drawOf {E : Type} (X : Ext E) (h : 1 ≤ X.draws) :
    Tr g P Op (fun x y => x = X.draw y) ((tapeOne g).drawOf X) (pull (raw X.draws)) :=
  Tr.value (d := raw X.draws) (tr_bare _ (Nat.mul_one _).symm fun _ _ => .inr (h.trans (Nat.mul_one _).ge)) fun w => by
    rw [rd_raw]; rfl
theorem six_zero : six.draw 0 = 0 := by
  have e (t : ℕ) : (point (0 : Fin 6 → Word) t).val = 0 := by unfold point; split <;> rfl
  show Aggregate.Flat.drawF 0 = 0
  simp only [Aggregate.Flat.drawF, Aggregate.Flat.ofCoords, e]
  simp
theorem tr_drawsOf {E : Type} [CommRing E] (X : Ext E) (h : 1 ≤ X.draws) (h0 : X.draw 0 = 0) (n : ℕ) :
    Tr g Op Op (fun x y => x = point (X.draw ∘ y)) (many ((tapeOne g).drawOf X) n) (pull (Decode.pi n (raw X.draws))) :=
  (tr_many h0 (tr_drawOf X h) n).mono (fun x y e => e.trans (funext fun i => by
    unfold point
    split
    · rfl
    · exact h0)) fun _ h => h

/-- The rows that 2^r times d words give. -/
def rowsOf (d r : ℕ) (v : List Word) (y t : ℕ) : ℕ := if y < 2 ^ r ∧ t < d then (v.getD (d * y + t) 0).val else 0
theorem tr_rows (d r : ℕ) (h : 1 ≤ d) : Tr g P Fr (fun v y => rowsOf d r v = fun i t => (point (point y i) t).val)
    ((tapeOne g).words (d * 2 ^ r)) (recv (Decode.pi (2 ^ r) (raw d))) := by
  have e : (Decode.pi (2 ^ r) (raw d)).w = d * 2 ^ r := by rw [w_pi, w_pi, w_word, Nat.mul_one, Nat.mul_comm]
  refine (tr_words _ e.symm (e ▸ Nat.mul_pos h (Nat.two_pow_pos r))).mono (fun v y e => ?_) fun _ h => h
  funext i t
  rw [e, rowsOf]
  unfold point
  by_cases hi : i < 2 ^ r
  · rw [dif_pos hi]
    by_cases ht : t < d
    · rw [dif_pos ht, if_pos ⟨hi, ht⟩]
      show _ = (rd (raw d) (fun j => pt v (i * (d * 1) + j)) ⟨t, ht⟩).val
      rw [rd_raw, Nat.mul_one, Nat.mul_comm i]
      rfl
    · rw [dif_neg ht, if_neg fun h => ht h.2]; rfl
  · rw [dif_neg hi, if_neg fun h => hi h.1]
    split <;> rfl

/-- The steps of n rounds with a message and a run of draws. -/
abbrev turns {M C : Type} (n : ℕ) (d : Decode M) (e : Decode C) : List Step := (List.range n).flatMap fun _ => [.msg d, .draw e]
theorem turns_add {M C : Type} (d : Decode M) (e : Decode C) (n : ℕ) : ∀ m, turns (m + n) d e = turns m d e ++ turns n d e
  | 0 => by simp
  | m + 1 => by
    rw [Nat.add_right_comm, turns, flatMap_const_succ, turns, flatMap_const_succ, List.append_assoc]
    exact congrArg _ (turns_add d e n m)

theorem tr_ring {C : Type} (step : ℕ → F → F → F → F → F) {k : (F × (ℕ → F)) × G × (ℕ → G) → Soft Tx A'}
    {q : F × (ℕ → F) → Prot C} {last : C → Act B} (h : ∀ o z, Tr g Any Q R (k (o, z)) (walk (q o) ss gs >>= last)) :
    ∀ (ks : List ℕ) {n : ℕ}, ks.length = n → ∀ st z,
    Tr g Any Q R ((tapeOne g).bothRounds six four false 6 step ks (st, z) >>= k)
      (walk ((ringRounds step ks st).bind q) (turns n ((raw 3).pair (raw 3)) (Decode.word.pair (raw 6)) ++ ss)
        (List.replicate n 6 ++ gs) >>= last)
  | [], _, rfl, st, z => by rw [Tape.bothRounds, pure_bind]; exact h st z
  | a :: ks, _, rfl, st, z => by
    rw [Tape.bothRounds, ringRounds, List.length_cons, turns, flatMap_const_succ, List.replicate_succ]
    simp only [ifDigest, Bool.false_eq_true, if_false, send_bind, ground_bind, List.cons_append, List.nil_append, walk_send,
      walk_nonced (gv := 6) (by norm_num) _ (raw 6) (by decide), recv_pair, bind_assoc, pure_bind]
    refine (tr_readOf six (by decide)).bind fun _ m₁ e₁ => (tr_readOf six (by decide)).bind fun _ m₂ e₂ =>
      (tr_grind (by norm_num)).bind fun _ _ _ => (tr_drawOf six (by decide)).bind fun _ x e₃ => ?_
    subst e₁ e₂ e₃
    exact (tr_ring step h ks rfl _ _).any

theorem tr_both {C : Type} (step : ℕ → F → F → F → F → F) {k : (F × (ℕ → F)) × G × (ℕ → G) → Soft Tx A'}
    {q : (F × (ℕ → F)) × G × (ℕ → G) → Prot C} {last : C → Act B}
    (h : ∀ o, Tr g Any Q R (k o) (walk (q o) ss gs >>= last)) : ∀ (ks : List ℕ) {n : ℕ}, ks.length = n → ∀ st,
    Tr g Any Q R ((tapeOne g).bothRounds six four true 6 step ks st >>= k)
      (walk ((Aggregate.Flat.bothRounds six four (some 6) step ks st).bind q)
        (turns n (((raw six.reads).pair (raw six.reads)).pair ((raw four.reads).pair (raw four.reads)))
          (Decode.word.pair ((raw six.draws).pair (raw four.draws))) ++ ss)
        (List.replicate n 6 ++ gs) >>= last)
  | [], _, rfl, st => by rw [Tape.bothRounds, pure_bind]; exact h st
  | a :: ks, _, rfl, st => by
    rw [Tape.bothRounds, Aggregate.Flat.bothRounds, List.length_cons, turns, flatMap_const_succ, List.replicate_succ]
    simp only [ifDigest, if_true, drawn, Option.elim_some, send_bind, ground_bind, List.cons_append, List.nil_append,
      walk_send, recv_pair, bind_assoc, pure_bind]
    refine (tr_readOf six (by decide)).bind fun _ m₁ e₁ => (tr_readOf six (by decide)).bind fun _ m₂ e₂ =>
      (tr_readOf four (by decide)).bind fun _ m₃ e₃ => (tr_readOf four (by decide)).bind fun _ m₄ e₄ => ?_
    rw [walk_nonced (gv := 6) (by norm_num) _ _ (by decide)]
    simp only [pull_pair, bind_assoc, pure_bind]
    refine (tr_grind (by norm_num)).bind fun _ _ _ => (tr_drawOf six (by decide)).bind fun _ x e₅ =>
      (tr_drawOf four (by decide)).bind fun _ y e₆ => ?_
    subst e₁ e₂ e₃ e₄ e₅ e₆
    exact (tr_both step h ks rfl _).any

theorem tr_digits {C : Type} {k : G × (ℕ → G) → Soft Tx A'} {q : G × (ℕ → G) → Prot C} {last : C → Act B}
    (h : ∀ o, Tr g Any Q R (k o) (walk (q o) ss gs >>= last)) : ∀ (ks : List ℕ) {n : ℕ}, ks.length = n → ∀ st,
    Tr g Any Q R ((tapeOne g).digitRounds four ks st >>= k)
      (walk ((Aggregate.Flat.digitRounds four ks st).bind q) (turns n ((raw four.reads).pair (raw four.reads)) (raw four.draws) ++ ss)
        (List.replicate n 0 ++ gs) >>= last)
  | [], _, rfl, st => by rw [Tape.digitRounds, pure_bind]; exact h st
  | a :: ks, _, rfl, st => by
    rw [Tape.digitRounds, Aggregate.Flat.digitRounds, List.length_cons, turns, flatMap_const_succ, List.replicate_succ]
    simp only [send_bind, draw_bind, List.cons_append, List.nil_append, walk_send, recv_pair, bind_assoc, pure_bind]
    refine (tr_readOf four (by decide)).bind fun _ m₁ e₁ => (tr_readOf four (by decide)).bind fun _ m₂ e₂ => ?_
    unfold draw
    rw [walk_chal, bind_assoc]
    refine ((tr_drawOf four (by decide)).congr fun t ht => ?_).bind fun _ y e₃ => ?_
    · exact congrArg (Calls.on g) (draws_zero (raw four.draws) ht (by decide) (by decide))
    · subst e₁ e₂ e₃
      exact (tr_digits h ks rfl _).any

end Refine.Flat
