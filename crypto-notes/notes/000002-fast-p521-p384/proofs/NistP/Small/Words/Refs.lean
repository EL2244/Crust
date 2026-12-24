import NistP.Small.Check.Refs
import NistP.Small.Words.Numbers
/-! # What reduceRef and checkRef compute -/
namespace NistP.Small
variable [rt : Routines]
open Isa
set_option exponentiation.threshold 600
variable {F : Calls}

def subs : List W → List W → W → List W
  | a :: r, m :: s, c => Op.eval .sbb a m c :: subs r s (Op.eval (.borrow 64) a m c)
  | _, _, _ => []

omit rt in
theorem subs_eq : ∀ (a m : List W) (c : Bool), a.length = m.length → number m + c.toNat ≤ number a → number (subs a m (W.ofBool c)) + number m + c.toNat = number a
  | [], [], c, _, h => by cases c <;> simp_all [subs, number]
  | a :: r, m :: s, c, l, h => by
    have hc : (W.ofBool c).toNat % 2 = c.toNat := by cases c <;> rfl
    have hd : (W.ofBool c &&& 1).toNat = c.toNat := by cases c <;> rfl
    have e : Op.eval (.borrow 64) a m (W.ofBool c) = W.ofBool (a.toNat < m.toNat + c.toNat) := by
      simp only [Op.eval, hc, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt m.isLt]
    have := a.isLt; have := m.isLt; have := c.toNat_le
    have ih := subs_eq r s (a.toNat < m.toNat + c.toNat) (by simpa using l)
    rw [subs, e]
    simp only [number, Op.eval, BitVec.toNat_sub, hd] at h ⊢
    by_cases b : a.toNat < m.toNat + c.toNat <;> simp only [b, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] at ih ⊢ <;> omega

omit rt in
theorem number_wordsOf {m : ℕ} (h : m < 2 ^ 576) : number (wordsOf m) = m := by
  simp only [wordsOf, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map, List.cons_append, number, BitVec.toNat_ofNat]
  omega

omit rt in
theorem nine {m : List W} (l : m.length = 9) : ∃ a b c d e f g h i, m = [a, b, c, d, e, f, g, h, i] := by
  match m, l with | [a, b, c, d, e, f, g, h, i], _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

omit rt in
theorem reduceRef_eval {m : List W} (l : m.length = 9) (x : List W) : let a := words x (List.range 9)
    (reduceRef m).eval F x = if number a < number m then a else subs a m 0 := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, rfl⟩ := nine l
  intro a
  have b := borrows_eq a [m0, m1, m2, m3, m4, m5, m6, m7, m8] false (by simp [a, words])
  have e : (reduceRef [m0, m1, m2, m3, m4, m5, m6, m7, m8]).eval F x = List.zipWith (Op.eval .mux (borrows a [m0, m1, m2, m3, m4, m5, m6, m7, m8] 0)) a
    (subs a [m0, m1, m2, m3, m4, m5, m6, m7, m8] 0) := by
    have s := (reduceRef [m0, m1, m2, m3, m4, m5, m6, m7, m8]).nodes_sat F x rfl
    have i := (reduceRef [m0, m1, m2, m3, m4, m5, m6, m7, m8]).nodes_in F x
    unfold Fn.eval
    generalize Fn.nodes _ _ _ = σ at s i
    simp only [reduceRef, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, List.append_nil] at s i ⊢
    simp only [a, words, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, borrows, subs, List.zipWith, s,
      ← i 0 (by omega), ← i 1 (by omega), ← i 2 (by omega), ← i 3 (by omega), ← i 4 (by omega), ← i 5 (by omega), ← i 6 (by omega), ← i 7 (by omega), ← i 8 (by omega)]
  rw [e, show (0 : W) = W.ofBool false from rfl, b]
  simp only [Bool.toNat_false, add_zero]
  split <;> rename_i h <;> simp only [h, decide_true, decide_false] <;> rfl

omit rt in
/-- STATUS: reduceRef subtracts m once from the number in nine words if that is at least m, and otherwise keeps it. -/
theorem reduceRef_number {m : ℕ} (h : m < 2 ^ 576) (x : List W) : ((reduceRef (wordsOf m)).eval F x).length = 9 ∧
    number ((reduceRef (wordsOf m)).eval F x) = if number (words x (List.range 9)) < m then number (words x (List.range 9)) else number (words x (List.range 9)) - m := by
  refine ⟨by simp [Fn.eval, reduceRef], ?_⟩
  have l : (wordsOf m).length = 9 := by simp [wordsOf]
  have e := number_wordsOf h
  have la : (words x (List.range 9)).length = 9 := by simp [words]
  rw [reduceRef_eval l]
  generalize wordsOf m = M at *
  generalize words x (List.range 9) = a at *
  subst e
  split
  · rfl
  · have := subs_eq a M false (la.trans l.symm) (by simp only [Bool.toNat_false]; omega)
    rw [show W.ofBool false = 0 from rfl, Bool.toNat_false] at this
    omega

omit rt in
theorem words_self {y : List W} {k : ℕ} (l : y.length = k) : words y (List.range k) = y :=
  List.ext_getElem (by simp [words, l]) fun i a b => by simp [words, b]
omit rt in
theorem range_self {y : List W} {k : ℕ} (l : y.length = k) : (List.range k).map (y.getD · 0) = y := words_self l

variable {C : Curve} {R : C.S} {q : ℕ} {X : Format q}

theorem reduceRef_lane {m : ℕ} (h : m < 2 ^ 576) (x : List W) : Lane.Holds X (ideal C R) x ((List.range 9).map (((reduceRef (wordsOf m)).eval F x).getD · 0))
    { name := "reduce", ins := [.const m, .data 0 (List.range' 0 9)], outs := [.data 0 (List.range 9) 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [m] := h1
  have h2 : _ = [number (words x (List.range 9))] := h2
  obtain ⟨l, e⟩ := reduceRef_number (F := F) h x
  simp only [List.map, h1, h2, ideal, asks] at pre
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, range_self l, words_self l, e]
  split
  · rw [Nat.mod_eq_of_lt ‹_›]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem checkRef_lane {m : ℕ} (h : m < 2 ^ 576) (x : List W) : Lane.Holds X (ideal C R) x ((List.range 1).map (((checkRef (wordsOf m)).eval F x).getD · 0))
    { name := "check", ins := [.data 0 [0], .data 0 (List.range' 1 9), .const m], outs := [.data 0 (List.range 1) 0] } := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, e⟩ := nine (m := wordsOf m) (by simp [wordsOf])
  have := check_lane (C := C) (R := R) (X := X) (f := (checkRef (wordsOf m)).eval F) (x := x) (m := wordsOf m) (by simp [wordsOf])
    (z := (x.getD 7 0 ||| (x.getD 5 0 ||| (x.getD 3 0 ||| (x.getD 1 0 ||| x.getD 9 0)))) ||| (x.getD 8 0 ||| (x.getD 6 0 ||| (x.getD 2 0 ||| x.getD 4 0))))
    (by simp only [words, List.range', List.map, List.forall_mem_cons, show (0 : W) = 0#64 from rfl, BitVec.or_eq_zero_iff]; simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨fun ⟨⟨g, e, c, a, i⟩, h, f, b, d⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨⟨g, e, c, a, i⟩, h, f, b, d⟩⟩) (by
      rw [e]
      have s := (checkRef [m0, m1, m2, m3, m4, m5, m6, m7, m8]).nodes_sat F x rfl
      have i := (checkRef [m0, m1, m2, m3, m4, m5, m6, m7, m8]).nodes_in F x
      unfold Fn.eval
      generalize Fn.nodes _ _ _ = σ at s i
      simp only [checkRef, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
        List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false] at s i ⊢
      simp only [words, List.range', List.map, borrows, s, Nat.reduceAdd, ← i 0 (by omega), ← i 1 (by omega), ← i 2 (by omega), ← i 3 (by omega), ← i 4 (by omega), ← i 5 (by omega),
        ← i 6 (by omega), ← i 7 (by omega), ← i 8 (by omega), ← i 9 (by omega)]
      rfl)
  rwa [number_wordsOf h] at this

omit rt in
theorem thenFn_eval {nIn f g : ℕ} (lf : ∀ x, (F.fn f x).length = 9) (lg : ∀ x, (F.fn g x).length = 9) (x : List W) : ∀ k,
    (thenFn nIn f g k).eval F x = (F.fn g)^[k] (F.fn f (words x (List.range nIn))) := by
  have size : ∀ k, (thenFn nIn f g k).nIn = nIn ∧ ((thenFn nIn f g k).body.foldl (Stmt.exec F.fn) ((List.range nIn).map (x.getD · 0)).toArray).size = nIn + 9 * (k + 1) := by
    intro k; induction k with
    | zero => simp [thenFn, Stmt.exec_size, Stmt.width]
    | succ k ih => exact ⟨rfl, by rw [thenFn, List.foldl_append, List.foldl_cons, List.foldl_nil, Stmt.exec_size, ih.2, Stmt.width]; omega⟩
  have last (v : Array W) (h a) (l : (F.fn h (a.map (Atom.eval fun i => v.getD i 0))).length = 9) :
      ((List.range' v.size 9).map Atom.n).map (Atom.eval fun i => (Stmt.exec F.fn v (.app h a 9)).getD i 0) = F.fn h (a.map (Atom.eval fun i => v.getD i 0)) :=
    List.ext_getElem (by rw [l]; simp) fun i p q => by
      have : i < 9 := by simpa using p
      rw [List.getElem_map, List.getElem_map, List.getElem_range', Atom.eval, Stmt.exec, append_list]
      generalize F.fn h _ = r at q ⊢
      simp [this, q]
  intro k
  induction k with
  | zero =>
    have := last ((List.range nIn).map (x.getD · 0)).toArray f ((List.range nIn).map .n) (lf _)
    simp only [List.size_toArray, List.length_map, List.length_range] at this
    refine this.trans (congrArg _ ?_)
    simp only [words, List.map_map]
    exact List.map_congr_left fun i hi => by simp [Atom.eval, List.mem_range.1 hi]
  | succ k ih =>
    have := last ((thenFn nIn f g k).body.foldl (Stmt.exec F.fn) ((List.range nIn).map (x.getD · 0)).toArray) g (thenFn nIn f g k).outs (lg _)
    rw [(size k).2] at this
    rw [Function.iterate_succ_apply', ← ih]
    simpa only [Fn.eval, Fn.nodes, thenFn, List.foldl_append, List.foldl_cons, List.foldl_nil, (size k).1] using this

end NistP.Small
