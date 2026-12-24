import NistP.Small.Dump.Data
import NistP.Kernel.All
/-! # In prepare_peer, what C tests and what is inverted as public do not depend on the random scale -/
namespace NistP.Small.Scale
open Isa

/-- The runs of the writer for a peer on the machine of tapeFn.  Inputs: T0, T1, T3, then T2 and the word for all that is not known.
Results: T3 after each run, and the operands of each INVERT for public numbers. -/
def shown (D : Dump) : Fn :=
  let r := D.writer
  let t := (D.pieces 3).foldl (init := Tape.start r) fun t x =>
    let t := (unroll D.form.unit x.1.length (decodeAll x.1)).foldl (init := t) fun t i =>
      let t := if i.code = 7 ∧ 16 ≤ i.n then { t with more := t.more ++ t.read (number9 i.a ++ number9 i.b) } else t
      t.step D.form r (.n r.nArg) i
    { t with more := t.more ++ t.read (number9 (slot (t0 + 3))) }
  ⟨r.nArg + 1, t.body.toList, t.more.toList⟩

/-- Bit i of m is set if node i may depend on the inputs that m first names. -/
def clean (m : ℕ) : List Atom → Bool
  | [] => true
  | .c _ :: r => clean m r
  | .n i :: r => bif Nat.testBit m i then false else clean m r
def spread : List Stmt → ℕ → ℕ → ℕ
  | [], _, m => m
  | s :: r, i, m => bif clean m s.atoms then spread r (i + s.width) m else spread r (i + s.width) (m ||| (2 ^ s.width - 1) <<< i)
/-- From input 27 on -/
def free (f : Fn) : Bool := f.nIn == 37 && !f.outs.isEmpty && clean (spread f.body f.nIn ((2 ^ 10 - 1) <<< 27)) f.outs
def Free (f : Fn) : Prop := f.outs ≠ [] ∧ ∀ F x y, (∀ i < 27, x.getD i 0 = y.getD i 0) → f.eval F x = f.eval F y

theorem clean_eval {m σ τ} (h : ∀ i, m.testBit i = false → σ i = τ i) : ∀ {l}, clean m l = true → l.map (Atom.eval σ) = l.map (Atom.eval τ)
  | [], _ => rfl
  | .c _ :: r, c => by simp only [List.map_cons, Atom.eval, clean_eval h (l := r) c]
  | .n i :: r, c => by
    cases e : m.testBit i <;> simp only [clean, e, cond_true, cond_false, reduceCtorEq] at c
    simp only [List.map_cons, Atom.eval, clean_eval h (l := r) c, h i e]

theorem cat_eq {σ τ} : ∀ {l : List Slice}, l.map (·.src.eval σ) = l.map (·.src.eval τ) → catNat σ l = catNat τ l
  | [], _ => rfl
  | _ :: _, h => by simp only [List.map_cons, List.cons.injEq] at h; simp only [catNat, h.1, cat_eq h.2]

theorem exec_same {fn v w} {s : Stmt} (z : v.size = w.size) (e : s.atoms.map (Atom.eval (v.getD · 0)) = s.atoms.map (Atom.eval (w.getD · 0))) (i) (h : v.size ≤ i) :
    (s.exec fn v).getD i 0 = (s.exec fn w).getD i 0 := by
  have one (a b : W) (q : a = b) : (v.push a).getD i 0 = (w.push b).getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, ← z, q, Array.getElem?_eq_none h, Array.getElem?_eq_none (z ▸ h)]
  cases s <;> simp only [Stmt.atoms, List.map_cons, List.cons.injEq, List.map_map, Function.comp_def] at e <;> simp only [Stmt.exec]
  · exact one _ _ (by rw [e.1, e.2.1, e.2.2.1])
  · exact one _ _ (by rw [catEval, catEval, cat_eq e])
  · rename_i x alts
    refine one _ _ ?_
    rw [e.1]
    generalize (x.eval _).toNat = k
    have := congrArg (·[k]?) e.2
    simp only [List.getElem?_map] at this
    rw [List.getD_eq_getElem?_getD]
    cases q : alts[k]? <;> [rfl; simpa only [q, Option.map_some, Option.some.injEq, Option.getD_some] using this]
  · rw [show List.map (fun x => Atom.eval (v.getD · 0) x) _ = List.map (fun x => Atom.eval (w.getD · 0) x) _ from e]
    generalize fn _ _ = y
    simp [append_list, Array.getD_eq_getD_getElem?, Array.getElem?_append_right h, Array.getElem?_append_right (z ▸ h), z]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Array.getElem?_eq_none (z ▸ h)]

theorem spread_ok {fn} : ∀ {l : List Stmt} {v w : Array W} {m}, v.size = w.size → (∀ i, m.testBit i = false → v.getD i 0 = w.getD i 0) →
    ∀ i, (spread l v.size m).testBit i = false → (l.foldl (Stmt.exec fn) v).getD i 0 = (l.foldl (Stmt.exec fn) w).getD i 0
  | [], _, _, _, _, h => h
  | s :: r, v, w, m, z, h => by
    have z' : (s.exec fn v).size = (s.exec fn w).size := by simp only [Stmt.exec_size, z]
    simp only [spread, List.foldl_cons, ← Stmt.exec_size fn]
    have old (i) (l : i < v.size) (b : m.testBit i = false) := ((s.exec_old fn v i l).trans (h i b)).trans (s.exec_old fn w i (z ▸ l)).symm
    cases c : clean m s.atoms <;> simp only [cond_true, cond_false] <;> refine spread_ok z' fun i b => ?_
    · simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at b
      rcases Nat.lt_or_ge i v.size with l | l
      · exact old i l b.1
      have : (s.exec fn v).size ≤ i := by have := b.2; simp [l] at this; rw [Stmt.exec_size]; omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none this, Array.getElem?_eq_none (z' ▸ this)]
    · exact (Nat.lt_or_ge i v.size).elim (old i · b) (exec_same z (clean_eval h c) i)

theorem free_sound {f : Fn} (h : free f = true) : Free f := by
  simp only [free, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  refine ⟨h.1.2, fun F x y e => clean_eval (fun i b => spread_ok (m := (2 ^ 10 - 1) <<< 27) (by simp) (fun i b => ?_) i (by rwa [List.size_toArray, List.length_map, List.length_range])) h.2⟩
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at b
  by_cases l : i < 27
  · simpa [Array.getD_eq_getD_getElem?, h.1.1, show i < 37 by omega] using e i l
  · have : 37 ≤ i := by simp [show 27 ≤ i by omega] at b; omega
    simp [Array.getD_eq_getD_getElem?, h.1.1, this]

end NistP.Small.Scale
