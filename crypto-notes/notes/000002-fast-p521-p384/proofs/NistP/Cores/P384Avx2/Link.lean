import NistP.Cores.Glue.Sound
import NistP.Arith.SlpEquiv
/-!
# Tools for reading a sequence of stages as a model
-/
namespace NistP.Cores.P384Avx2
open NistP.Arith NistP.Arith.Net NistP.Arith.Glue

variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The `n` values from place `s` on. -/
def slice (a : List R) (s n : ℕ) : List R := (List.range' s n).map (a.getD · ((0 : ℤ) : R))

def vars (s n : ℕ) : List Expr := (List.range' s n).map .var

theorem vars_eval (a : List R) (s n : ℕ) : (vars s n).map (·.eval a) = slice a s n := by
  simp [vars, slice, Expr.eval]

theorem slice_left {a b : List R} {s n : ℕ} (h : s + n ≤ a.length) : slice (a ++ b) s n = slice a s n :=
  List.map_congr_left fun i hi => by
    have := List.mem_range'_1.1 hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < a.length by omega)]

theorem slice_right {a b : List R} {s n : ℕ} (hs : a.length = s) (hn : b.length = n) : slice (a ++ b) s n = b := by
  subst hs hn
  refine List.ext_getElem (by simp [slice]) fun i h _ => ?_
  simp [slice, List.getD_eq_getElem?_getD, *]

theorem slice_self {a : List R} {n : ℕ} (h : a.length = n) : slice a 0 n = a := slice_right (a := []) rfl h

theorem slice_add (a : List R) (s n k : ℕ) : slice a s (n + k) = slice a s n ++ slice a (s + n) k := by
  simp only [slice, ← List.map_append, List.range'_append_1]

theorem length_slice (a : List R) (s n : ℕ) : (slice a s n).length = n := by simp [slice]

theorem length_eval (q : Slp) (a : List R) : (q.eval a).length = q.outs.length := by simp [Slp.eval]

/-- A chain that applies one program to all its inputs. -/
def single (q : Slp) (n : ℕ) : Chain := ⟨n, [(q, vars 0 n)], vars n q.outs.length⟩

theorem one_eval {q : Slp} {n : ℕ} {a : List R} (h : a.length = n) : (single q n).eval a = q.eval a := by
  simp only [single, Chain.eval, Chain.run, vars_eval, slice_self h, slice_right h (length_eval q a)]

def _root_.NistP.Expr.readsAny (u : List ℕ) : Expr → Bool
  | .var i => u.contains i
  | .const _ => false
  | .add a b | .sub a b | .mul a b => a.readsAny u || b.readsAny u
  | .neg a | .smul _ a | .sq a => a.readsAny u

private theorem eval_unread {u : List ℕ} {a b : List R} (h : ∀ i ∉ u, a.getD i ((0 : ℤ) : R) = b.getD i ((0 : ℤ) : R)) :
    ∀ e : Expr, e.readsAny u = false → e.eval a = e.eval b
  | .var i, r => h i (by simpa [Expr.readsAny] using r)
  | .const _, _ => rfl
  | .add x y, r | .sub x y, r | .mul x y, r => by
    simp only [Expr.readsAny, Bool.or_eq_false_iff] at r
    simp only [Expr.eval, eval_unread h x r.1, eval_unread h y r.2]
  | .neg x, r | .smul _ x, r | .sq x, r => by simp only [Expr.eval, eval_unread h x r]

/-- A program gives the same on inputs that differ only in places that it does not read. -/
theorem eval_unread_eq (q : Slp) (u : List ℕ) (hq : (q.lines.all (!·.readsAny u) && q.outs.all (!u.contains ·)) = true)
    {a b : List R} (hl : a.length = b.length) (h : ∀ i ∉ u, a.getD i ((0 : ℤ) : R) = b.getD i ((0 : ℤ) : R)) :
    q.eval a = q.eval b := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hq
  have key : ∀ (l : List Expr) (a b : List R), (∀ e ∈ l, e.readsAny u = false) → a.length = b.length →
      (∀ i ∉ u, a.getD i ((0 : ℤ) : R) = b.getD i ((0 : ℤ) : R)) →
      ∀ i ∉ u, (Slp.runLines a l).getD i ((0 : ℤ) : R) = (Slp.runLines b l).getD i ((0 : ℤ) : R) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ h => h
    | cons e l ih =>
      intro a b r hl h
      refine ih (a ++ [e.eval a]) (b ++ [e.eval b]) (fun x hx => r x (List.mem_cons_of_mem _ hx)) (by simp [hl]) fun i hi => ?_
      rw [eval_unread h e (r e (List.mem_cons_self ..))]
      by_cases c : i < a.length
      · have := h i hi
        simp only [List.getD_eq_getElem?_getD] at this ⊢
        rwa [List.getElem?_append_left c, List.getElem?_append_left (hl ▸ c)]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
  exact List.map_congr_left fun i hi => key _ a b hq.1 hl h i (by simpa using hq.2 i hi)

/-- The elements `b .. b + n - 1` as linear forms, and their values. -/
def vs (b n : ℕ) : List Lin := (List.range' b n).map Lin.var

def at' {m : ℕ} (v : ℕ → ZMod m) (b n : ℕ) : List (ZMod m) := (List.range' b n).map v

theorem vs_eval {m : ℕ} (v : ℕ → ZMod m) (b n : ℕ) : (vs b n).map (·.eval v) = at' v b n := by simp [vs, at']

theorem length_at {m : ℕ} (v : ℕ → ZMod m) (b n : ℕ) : (at' v b n).length = n := by simp [at']

theorem getD_at {m : ℕ} (v : ℕ → ZMod m) {b n i : ℕ} (h : i < n) (d) : (at' v b n).getD i d = v (b + i) := by
  simp [at', List.getD_eq_getElem?_getD, h]

/-- The relation of a stage that is among the steps. -/
theorem stage {m : ℕ} {rel : ℕ → List (ZMod m) → List (ZMod m) → Prop} {fs : List FStep} {v : ℕ → ZMod m}
    (h : ∀ x ∈ fs, x.Holds (withPick rel) v) {id b n : ℕ} {args : List Lin} (hm : ⟨id, args, b, n⟩ ∈ fs)
    (hi : id < 2 ^ 20 := by decide) : rel id (args.map (·.eval v)) (at' v b n) := by
  have := h _ hm
  rwa [FStep.Holds, withPick, ite_eq_left hi] at this

end NistP.Cores.P384Avx2
