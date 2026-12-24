import Sylvanite.Spec.Code.ZqDefs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Sylvanite.Gen.T.Zq
/-! Vocabulary for the statements about arithmetic modulo q. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- The polynomial whose coefficients are the entries. -/
noncomputable def poly (q : ℕ) (l : List U64) : Polynomial (ZMod q) :=
  ∑ i ∈ Finset.range l.length, Polynomial.monomial i (vw q l i)

/-- The largest term added to a word of an accumulator. -/
def accB (q : ℕ) : ℕ := if q < 2 ^ 32 then 2 ^ 32 - 1 else (2 ^ 24 - 1) ^ 2

/-- The value of an accumulator. -/
def accVal (q : ℕ) (s : zq.Acc) : ℕ :=
  if q < 2 ^ 32 then s.lo.val + s.mid.val * 2 ^ 32 else s.lo.val + s.mid.val * 2 ^ 24 + s.hi.val * 2 ^ 48

/-- `s` holds `v`, and each word at most `n` terms; a product counts twice. -/
structure Acc.Rep (q : ℕ) (s : zq.Acc) (n : ℕ) (v : ZMod q) : Prop where
  lo : s.lo.val ≤ n * accB q
  mid : s.mid.val ≤ n * accB q
  hi : s.hi.val ≤ n * accB q
  val : (accVal q s : ZMod q) = v

/-- `s` has `len` entries and holds `f` after at most `k` calls of axpy and mac. -/
structure AccVec.Rep (q : ℕ) (s : zq.AccVec) (len k : ℕ) (f : ℕ → ZMod q) : Prop where
  lo : s.lo.val.length = len
  mid : s.mid.val.length = len
  hi : s.hi.val.length = len
  val : ∀ i < len, Acc.Rep q ⟨s.lo.val[i]!, s.mid.val[i]!, s.hi.val[i]!⟩ (2 * k) (f i)

example : QOk 1073479681 ∧ QOk 35154307317761 := by decide

theorem vw_of_le {q : ℕ} {l : List U64} {i : ℕ} (h : l.length ≤ i) : vw q l i = 0 := by
  unfold vw; rw [getElem!_neg l i (by omega)]; exact Nat.cast_zero

theorem get_set (l : List U64) {i : ℕ} (x : U64) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem vw_set (q : ℕ) (l : List U64) {i : ℕ} (x : U64) (hi : i < l.length) (j : ℕ) :
    vw q (l.set i x) j = if j = i then (x.val : ZMod q) else vw q l j := by
  unfold vw; rw [get_set l x hi]; split_ifs <;> rfl

theorem Bd.set {B : ℕ} {l : List U64} (h : Bd B l) (i : ℕ) {x : U64} (hx : x.val < B) :
    Bd B (l.set i x) := by
  intro j hj
  rw [List.length_set] at hj
  by_cases hi : i < l.length
  · rw [get_set l x hi]; split_ifs; exacts [hx, h j hj]
  · rw [List.set_eq_of_length_le (by omega)]; exact h j hj

theorem Bd.mono {B C : ℕ} {l : List U64} (h : Bd B l) (hB : B ≤ C) : Bd C l :=
  fun i hi => (h i hi).trans_le hB

theorem Bd.get {B : ℕ} {l : List U64} (h : Bd B l) {i : ℕ} (hi : i < l.length) : l[i].val < B := by
  have := h i hi; rwa [getElem!_pos l i hi] at this

theorem vw_get (q : ℕ) {l : List U64} {i : ℕ} (hi : i < l.length) : (l[i].val : ZMod q) = vw q l i := by
  unfold vw; rw [getElem!_pos l i hi]

/-- Reduced lists with the same residues are equal. -/
theorem Bd.ext {q : ℕ} {a b : List U64} (ha : Bd q a) (hb : Bd q b) (hl : a.length = b.length)
    (h : ∀ i < a.length, vw q a i = vw q b i) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 ((vw_get q h1).trans ((h i h1).trans (vw_get q h2).symm))
  rw [Nat.mod_eq_of_lt (ha.get h1), Nat.mod_eq_of_lt (hb.get h2)] at this
  exact UScalar.eq_of_val_eq this

theorem coeff_poly (q : ℕ) (l : List U64) (i : ℕ) : (poly q l).coeff i = vw q l i := by
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h; · rfl
  rw [vw_of_le (by omega)]

end Sylvanite.Impl
