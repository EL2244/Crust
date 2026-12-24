import NistP.Read.Copy.Cpp
/-! # The lexer under `reading` does not depend on the number of turns of its loop -/
namespace PQ.Witness.Lexer
open Lean Elab Term in
/-- The definition of `lex`, with another end for the range of the loop whose state holds the lines. -/
elab "lex_until " k:term : term => do
  let k ← elabTermEnsuringType k (mkConst ``Nat)
  return (← getConstInfoDefn ``NistP.Read.NistP.Edge.C.lex).value.replace fun e =>
    let a := e.getAppArgs
    if e.isAppOfArity ``forIn 8 && a[4]!.isAppOf ``Prod && a[4]!.appFn!.appArg!.isAppOf ``NistP.Read.Array then
      some (mkAppN e.getAppFn (a.set! 5 (mkApp a[5]!.appFn! k)))
    else none

open NistP.Read NistP.Read.NistP.Edge.C

def lexUntil (k : Nat) : Text → Bool → Except NistP.Read.String (NistP.Read.Array (NistP.Read.Array Tok)) := lex_until k

/-- A loop that moves towards `n` and ends there. -/
theorem loop_eq {ε σ : Type} {f : Nat → σ → Except ε (ForInStep σ)} (place : σ → Nat) (n : Nat)
    (ends : ∀ x s, n ≤ place s → f x s = .ok (.done s)) (moves : ∀ x s t, place s < n → f x s = .ok (.yield t) → place s < place t)
    {j k x s} (hj : n ≤ place s + j) (hk : n ≤ place s + k) : Range.loop f j x s = Range.loop f k x s := by
  have stays {k x s} (h : n ≤ place s) : Range.loop f k x s = .ok s := by
    cases k
    · rfl
    · rw [Range.loop, ends _ _ h]; rfl
  induction j generalizing k x s with
  | zero => rw [stays hj, stays hj]
  | succ j ih =>
    by_cases h : n ≤ place s
    · rw [stays h, stays h]
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Range.loop, Range.loop]
    match e : f x s with
    | .error _ | .ok (.done _) => rfl
    | .ok (.yield t) => exact have := moves x s t (by omega) e; ih (by omega) (by omega)

/-- The search for the end of a token. -/
theorem found (stop : Nat → Bool) : ∀ k i, let r := Range.loop (m := Id) (fun j (_ : Option Nat × Unit) =>
    if stop j = true then pure (.done (some j, ())) else pure (.yield (none, ()))) k i (none, ())
    r.1 = none ∨ ∃ j, r.1 = some j ∧ i ≤ j ∧ stop j
  | 0, _ => .inl rfl
  | k + 1, i => by
    dsimp only [Range.loop]
    split
    · exact .inr ⟨i, rfl, Nat.le_refl _, ‹_›⟩
    · exact (found stop k (i + 1)).imp_right fun ⟨j, a, b, c⟩ => ⟨j, a, by omega, c⟩

theorem branch {α : Type} {c p : Prop} [Decidable c] {a b r : α} (ha : c → a = r → p) (hb : ¬c → b = r → p) : ite c a b = r → p := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- Each turn takes at least one character, so turns beyond the size of the text change nothing. -/
theorem turns {k text sys} (h : text.size ≤ k) : lexUntil k text sys = lex text sys := by
  unfold lexUntil lex
  extract_lets +onlyGivenNames a n ch cut upTo
  have up (i stop) : upTo i stop = n ∨ i ≤ upTo i stop ∧ stop (upTo i stop) := by
    have := found stop (n - i) i
    dsimp only [upTo, forIn, bind, Id.run] at this ⊢
    rcases this with e | ⟨j, e, b, c⟩ <;> rw [e]
    · exact .inl rfl
    · exact .inr ⟨b, c⟩
  clear_value upTo cut
  refine congrArg (bind _) (funext fun _ => congrArg (bind · _) (loop_eq (·.2.2.2) n ?_ ?_ 
    (Nat.le_trans h (Nat.le_add_left k 0)) (Nat.le_add_left n 0)))
  · exact fun _ _ h => ite_eq_left h
  intro _ ⟨lines, line, space, i⟩ t (hi : i < n) e
  have far (stop) (h : stop i = false) : i < upTo i stop := by
    rcases up i stop with a | ⟨a, b⟩
    · omega
    · exact Nat.lt_of_le_of_ne a fun c => by rw [← c, h] at b; cases b
  have near (j stop) (h : i < j) : i < upTo j stop := by rcases up j stop with a | a <;> omega
  dsimp only [bind, pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw] at e
  revert e
  repeat' refine branch (fun _ => ?_) fun _ => ?_
  all_goals intro e; cases e
  all_goals dsimp only
  all_goals try split
  all_goals first | omega | exact Nat.lt_succ_of_lt (near _ _ (Nat.lt_succ_self _)) | exact Nat.lt_add_right 2 (near _ _ (by omega)) | skip
  all_goals apply far
  · exact Bool.eq_false_iff.2 ‹_›
  · rename_i digit _
    rcases Bool.or_eq_true_iff.1 digit with d | d
    · simp only [isWord, NistP.Read.Char.isAlphanum, d, Bool.or_true, Bool.true_or, Bool.not_true]
    · simp only [(Bool.and_eq_true_iff.1 d).1, Bool.or_true, Bool.true_or, Bool.not_true]
  · rename_i word _
    simp only [word, Bool.not_true]

/-- The end does bound this loop: two turns read the line `a`, one does not. -/
theorem short : ((lexUntil 2 (.of [.singleton (.ofNat 97), .singleton (.ofNat 10)]) false).toOption.map (·.size) = some 1 ∧
    (lexUntil 1 (.of [.singleton (.ofNat 97), .singleton (.ofNat 10)]) false).toOption.map (·.size) = none) := by decide +kernel

end PQ.Witness.Lexer
