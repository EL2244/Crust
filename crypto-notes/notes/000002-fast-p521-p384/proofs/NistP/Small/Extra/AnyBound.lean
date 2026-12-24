import NistP.Small.Check.ExtraBounds
import NistP.Small.Words.Refs
import NistP.Small.Plan
/-! # CHECK and REDUCE with a bound that is an input -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Sym NistP.Word
set_option exponentiation.threshold 600
variable {F : Calls} {C : Curve} {R : C.S} {q : ℕ} {X : Format q}

omit rt in
theorem wordsOf_number {m : List W} (l : m.length = 9) : wordsOf (number m) = m ∧ number m < 2 ^ 576 := by
  obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine l
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt; have := f.isLt; have := g.isLt; have := h.isLt; have := i.isLt
  refine ⟨?_, by simp only [number]; omega⟩
  simp only [wordsOf, List.range_succ, List.range_zero, List.nil_append, List.map, List.cons_append, number, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

omit rt in
theorem any_eval (x : List W) : reduceAny.eval F x = (reduceRef (words x (List.range' 9 9))).eval F x ∧ checkAny.eval F x = (checkRef (words x (List.range' 10 9))).eval F x := by
  constructor
  · have s := reduceAny.nodes_sat F x rfl
    have i := reduceAny.nodes_in F x
    have t := (reduceRef (words x (List.range' 9 9))).nodes_sat F x rfl
    have j := (reduceRef (words x (List.range' 9 9))).nodes_in F x
    unfold Fn.eval
    generalize Fn.nodes _ reduceAny _ = σ at s i
    generalize Fn.nodes _ _ _ = τ at t j
    simp only [reduceAny, reduceRef, words, List.range', List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, List.append_nil] at s i t j ⊢
    simp only [s, t, i 0 (by omega), i 1 (by omega), i 2 (by omega), i 3 (by omega), i 4 (by omega), i 5 (by omega), i 6 (by omega), i 7 (by omega), i 8 (by omega), i 9 (by omega), i 10 (by omega), i 11 (by omega), i 12 (by omega), i 13 (by omega), i 14 (by omega), i 15 (by omega), i 16 (by omega), i 17 (by omega),
      j 0 (by omega), j 1 (by omega), j 2 (by omega), j 3 (by omega), j 4 (by omega), j 5 (by omega), j 6 (by omega), j 7 (by omega), j 8 (by omega)]
  · have s := checkAny.nodes_sat F x rfl
    have i := checkAny.nodes_in F x
    have t := (checkRef (words x (List.range' 10 9))).nodes_sat F x rfl
    have j := (checkRef (words x (List.range' 10 9))).nodes_in F x
    unfold Fn.eval
    generalize Fn.nodes _ checkAny _ = σ at s i
    generalize Fn.nodes _ _ _ = τ at t j
    simp only [checkAny, checkRef, words, List.range', List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, List.append_nil] at s i t j ⊢
    simp only [s, t, i 0 (by omega), i 1 (by omega), i 2 (by omega), i 3 (by omega), i 4 (by omega), i 5 (by omega), i 6 (by omega), i 7 (by omega), i 8 (by omega), i 9 (by omega), i 10 (by omega), i 11 (by omega), i 12 (by omega), i 13 (by omega), i 14 (by omega), i 15 (by omega), i 16 (by omega), i 17 (by omega), i 18 (by omega),
      j 0 (by omega), j 1 (by omega), j 2 (by omega), j 3 (by omega), j 4 (by omega), j 5 (by omega), j 6 (by omega), j 7 (by omega), j 8 (by omega), j 9 (by omega)]

theorem bound_lane (k : Bool) (x : List W) : (boundLane k).Holds X (ideal C R) x ((List.range (boundFn k).outs.length).map (((boundFn k).eval F x).getD · 0)) := by
  cases k
  · obtain ⟨e, lt⟩ := wordsOf_number (m := words x (List.range' 9 9)) (by simp [words])
    have := reduceRef_lane (C := C) (R := R) (X := X) (F := F) lt x
    rw [e, ← (any_eval x).1] at this
    exact fun a vs h => this a vs (by rcases h with _ | ⟨h1, h⟩; exact .cons h1 h)
  · obtain ⟨e, lt⟩ := wordsOf_number (m := words x (List.range' 10 9)) (by simp [words])
    have := checkRef_lane (C := C) (R := R) (X := X) (F := F) lt x
    rw [e, ← (any_eval x).2] at this
    exact fun a vs h => this a vs (by rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h⟩⟩⟩; exact .cons h1 (.cons h2 (.cons h3 h)))

theorem orBound_sound {J : Type} {test : J → Trie Fn → Fn → Option (List Lane × Fn)} {j t f r} (ht : Inlines F t) (h : ∀ j, test j t f = some r → Judged X (ideal C R) F f r)
    (e : orBound test j t f = some r) : Judged X (ideal C R) F f r := by
  rcases j with j | k
  · exact h j e
  · simp only [orBound, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at e
    obtain ⟨⟨l, a⟩, rfl⟩ := e
    exact ⟨fun x L hL => by rw [List.mem_singleton.1 hL, l, alike_sound ht a]; exact bound_lane k x, fun _ => rfl⟩

end NistP.Small
