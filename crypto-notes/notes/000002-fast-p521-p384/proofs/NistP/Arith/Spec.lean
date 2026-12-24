import Isa.IR
import NistP.Formulas.Slp
import NistP.Arith.Double
/-!
# Arithmetic specifications of word functions

A word stands for the integer of a stated range that it is congruent to modulo 2^64; a weighted sum of
such integers is a "field element".  A specification says: if the inputs lie in their ranges, so do the
outputs, and the output elements are congruent modulo `m` to a straight-line program of the input
elements (`m = 0`: equal as integers).
-/
namespace NistP.Arith
open Isa

structure Rng where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

def Rng.full : Rng := ⟨0, 2 ^ 64 - 1⟩

/-- The integer in `[lo, lo + 2^64)` that is congruent to `w`. -/
def dec (lo : Int) (w : W) : Int := lo + ((w.toNat : Int) - lo) % 2 ^ 64

/-- Ranges of the words of a list, by index; words not named have the full unsigned range. -/
abbrev Ranges := List (Nat × Rng)

def Ranges.get (rs : Ranges) (i : Nat) : Rng := (rs.lookup i).getD Rng.full

/-- Word `i` of a list; an index `(k + 1) * 2^24 + i` names the integer that word `i` stands for as a double on the grid `k`. -/
def vword (x : List W) (i : Nat) : W := vext (x.getD · 0) i

/-- The atom for index `i` of a side whose word `i % 2^24` is `a`. -/
def vAtom (i : Nat) : Atom → Option Atom
  | .c v => some (.c (if i < vbase then v else f2i (i / vbase - 1) v))
  | .n n => if n < vbase then some (.n (i / vbase * vbase + n)) else none

def listAt (l : List Atom) (i : Nat) : Option Atom := vAtom i (l.getD (i % vbase) (.c 0))

theorem vword_lt {i : Nat} (h : i < vbase) (x : List W) : vword x i = x.getD i 0 := ite_eq_left h

theorem vword_congr {x y : List W} {i : Nat} (h : x.getD (i % vbase) 0 = y.getD (i % vbase) 0) : vword x i = vword y i := by
  unfold vword vext
  split
  · rename_i hi; rwa [Nat.mod_eq_of_lt hi] at h
  · simp only [h]

theorem node_div_mod {B i n : Nat} (h : n < B) : (i / B * B + n) / B = i / B ∧ (i / B * B + n) % B = n ∧
    (i / B * B + n < B ↔ i < B) := by
  have hB : 0 < B := Nat.zero_lt_of_lt h
  refine ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h], fun k => ?_, fun k => ?_⟩
  · refine Nat.lt_of_not_le fun hi => ?_
    have := Nat.mul_le_mul_right B ((Nat.le_div_iff_mul_le hB).2 (by omega : 1 * B ≤ i))
    omega
  · rw [Nat.div_eq_of_lt k]; omega

theorem evalN (σ : Nat → W) (n : Nat) : (Atom.n n).eval σ = σ n := by rw [Atom.eval]

theorem vext_lt {σ : Nat → W} {i : Nat} (h : i < vbase) : vext σ i = σ i := ite_eq_left h
theorem vext_ge {σ : Nat → W} {i : Nat} (h : ¬ i < vbase) : vext σ i = f2i (i / vbase - 1) (σ (i % vbase)) := ite_eq_right h

theorem listAt_eval {σ : Nat → W} {l : List Atom} {i : Nat} {a : Atom} (h : listAt l i = some a) :
    vword (l.map (·.eval σ)) i = a.eval (vext σ) := by
  have e : (l.map (·.eval σ)).getD (i % vbase) 0 = (l.getD (i % vbase) (.c 0)).eval σ := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i % vbase]? <;> rfl
  unfold listAt at h
  generalize l.getD (i % vbase) (.c 0) = b at h e
  unfold vword
  cases b with
  | c v =>
    obtain rfl := Option.some.inj h
    by_cases hi : i < vbase
    · rw [Nat.mod_eq_of_lt hi] at e
      rw [vext_lt hi, ite_eq_left hi, e]; simp only [Atom.eval]
    · rw [vext_ge hi, ite_eq_right hi, e]; simp only [Atom.eval]
  | n n =>
    by_cases hn : n < vbase
    · rw [vAtom, ite_eq_left hn] at h
      obtain rfl := Option.some.inj h
      obtain ⟨e1, e2, e3⟩ := node_div_mod (i := i) hn
      rw [evalN] at e ⊢
      by_cases hi : i < vbase
      · rw [Nat.mod_eq_of_lt hi] at e
        rw [vext_lt hi, vext_lt (e3.2 hi), Nat.div_eq_of_lt hi, Nat.zero_mul, Nat.zero_add]; exact e
      · rw [vext_ge hi, vext_ge (fun k => hi (e3.1 k)), e1, e2, e]
    · rw [vAtom, ite_eq_right hn] at h; cases h

def Ranges.int (rs : Ranges) (x : List W) (i : Nat) : Int := dec (rs.get i).lo (vword x i)

theorem Ranges.int_lt (rs : Ranges) (x : List W) {i : Nat} (h : i < vbase) :
    rs.int x i = dec (rs.get i).lo (x.getD i 0) := by rw [Ranges.int, vword_lt h]

/-- Indices of words with their weights. -/
abbrev Fe := List (Nat × Int)

def Fe.val (rs : Ranges) (x : List W) : Fe → Int
  | [] => 0
  | (i, c) :: r => c * rs.int x i + Fe.val rs x r

/-- Value of an expression whose variables are given by a function. -/
def relVal (g : Nat → Int) : Expr → Int
  | .var i => g i
  | .const c => c
  | .add a b => relVal g a + relVal g b
  | .sub a b => relVal g a - relVal g b
  | .neg a => - relVal g a
  | .smul c a => c * relVal g a
  | .mul a b => relVal g a * relVal g b
  | .sq a => relVal g a * relVal g a

/-- A side of a specification: ranges of words, ranges of whole sums, the elements, and
ranges and divisors of polynomials in the words. -/
structure Side where
  words : Ranges
  sums : List (Fe × Rng)
  elems : List Fe
  rels : List (Expr × Rng) := []   -- polynomials in the integers of the words (variable i: word i), with ranges
  dvds : List (Expr × Int) := []   -- such polynomials, each with a number that divides it
  deriving DecidableEq, Repr, Inhabited

def Side.InRange (s : Side) (x : List W) : Prop :=
  (∀ e ∈ s.words, s.words.int x e.1 ≤ (s.words.get e.1).hi) ∧
  (∀ e ∈ s.sums, e.2.lo ≤ e.1.val s.words x ∧ e.1.val s.words x ≤ e.2.hi) ∧
  (∀ e ∈ s.rels, e.2.lo ≤ relVal (s.words.int x) e.1 ∧ relVal (s.words.int x) e.1 ≤ e.2.hi) ∧
  (∀ e ∈ s.dvds, e.2 ∣ relVal (s.words.int x) e.1)

def Side.vals (s : Side) (x : List W) : List Int := s.elems.map (·.val s.words x)

structure Spec where
  m : Nat
  inp : Side
  out : Side
  prog : Slp
  deriving DecidableEq, Repr, Inhabited

def Congr (m : Nat) (a b : List Int) : Prop :=
  a.length = b.length ∧ ∀ k, (m : Int) ∣ a.getD k 0 - b.getD k 0

/-- `f` meets the specification, and its assumptions `P` follow from the ranges. -/
def Spec.Holds (s : Spec) (f : List W → List W) (P : List W → Prop) : Prop :=
  ∀ x, s.inp.InRange x → P x ∧ s.out.InRange (f x) ∧ Congr s.m (s.out.vals (f x)) (s.prog.eval (s.inp.vals x))

end NistP.Arith
