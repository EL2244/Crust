import Rust.GlazeLastingRing.Funs
import Refine.GlazeLasting.Statement.Arith
/-! # Rows and covers (section 3 of specs/glaze-lasting.md)

A row is the polynomial of degree below 12 with twelve values at the points 1 to 12, and column c is the point 13 + c. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset Polynomial

/-- One value for each column. -/
abbrev Cols := Fin 31 → ZQ
def IsCols (a : Std.Array zq.Zq 31#usize) (v : Cols) : Prop := AreZ a.val (List.ofFn v)
/-- The table holds these rows, column by column. -/
def IsTable (t : code.Table) (T : List Cols) : Prop := t.rows.val = T.length ∧ t.data.val.length = 31 * T.length ∧
  ∀ c : Fin 31, ∀ r < T.length, IsZ t.data.val[c.val * T.length + r]! (T[r]! c)
/-- The same in groups of four rows, with rows of zeros after the last. -/
def IsGrouped (g : code.Grouped) (W : List Cols) : Prop := g.rows.val = W.length ∧ g.groups.val = (W.length + 3) / 4 ∧
  g.data.val.length = 31 * g.groups.val ∧ ∀ c : Fin 31, ∀ k < g.groups.val, IsFour (2 ^ 28) g.data.val[c.val * g.groups.val + k]! fun l => W.getD (4 * k + l) 0 c

namespace Code
/-- The polynomial of degree below n with the values v, and then zeros, at the n points from first on. -/
def through (first n : ℕ) (v : List ZQ) : ZQ[X] := Lagrange.interpolate (range n) (fun j => ((first + j : ℕ) : ZQ)) (v.getD · 0)
def atCols (p : ZQ[X]) : Cols := fun c => p.eval ((13 + c.val : ℕ) : ZQ)
/-- The sum over the points 1 to 12. -/
def summed (p : ZQ[X]) : ZQ := ∑ j ∈ range 12, p.eval ((1 + j : ℕ) : ZQ)
/-- The rows that a list of values fills, with 0 at spare places. -/
def encode (v : List ZQ) : List Cols := (List.range ((v.length + 11) / 12)).map fun r => atCols (through 1 12 (v.drop (12 * r)))
/-- The sum over the rows of W of each times the row of V that lies first places further, column by column. -/
def dot (W V : List Cols) (first : ℕ) : Cols := ∑ r ∈ range W.length, W[r]! * V[first + r]!
/-- The polynomial of degree 22 at most with the values v at the first 23 columns, at all columns, and its sum. -/
def extend (v : List ZQ) : Cols := atCols (through 13 23 v)
def total (v : List ZQ) : ZQ := summed (through 13 23 v)
/-- The value at column 22 that gives the sum t beside 22 values at the first columns (Completes). -/
def last (v : List ZQ) (t : ZQ) : ZQ := (t - total (v.take 22)) / total (.replicate 22 0 ++ [1])
def complete (v : List ZQ) (t : ZQ) : Cols := extend (v.take 22 ++ [last v t])
def Completes : Prop := ∀ v t, 22 ≤ v.length → total (v.take 22 ++ [last v t]) = t

/-- The calls of code.rs, but for extend_row, which the set-up alone uses, and Table::zero (Code.Zero). -/
class Laws : Prop where
  erase : ∀ t T (r : Usize), IsTable t T → r.val < T.length → code.Table.erase t r ⦃ t' => IsTable t' (T.set r.val 0) ⦄
  row : ∀ t T (r : Usize), IsTable t T → r.val < T.length → code.Table.row t r ⦃ a => IsCols a T[r.val]! ⦄
  encode : ∀ (x : Slice zq.Zq) v, AreZ x.val v → v.length ≤ 2 ^ 24 → code.encode x ⦃ t => IsTable t (encode v) ⦄
  dot : ∀ w W t V (first : Usize), IsTable w W → IsTable t V → first.val + W.length ≤ V.length → W.length ≤ 2 ^ 22 →
    code.dot w t first ⦃ a => IsCols a (dot W V first.val) ⦄
  grouped : ∀ (x : Slice zq.Zq) v, AreZ x.val v → v.length ≤ 2 ^ 24 → code.encode_grouped x ⦃ g => IsGrouped g (Code.encode v) ⦄
  dots : ∀ (w : Slice code.Grouped) Ws t V n, List.Forall₂ IsGrouped w.val Ws → Ws ≠ [] → (∀ W ∈ Ws, W.length = n) → IsTable t V →
    n ≤ V.length → V.length ≤ 2 ^ 24 → code.dots w t ⦃ a => List.Forall₂ IsCols a.val (Ws.map (Code.dot · V 0)) ⦄
  extend : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 23 ≤ v.length → code.extend x ⦃ a => IsCols a (extend v) ⦄
  total : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 23 ≤ v.length → code.total x ⦃ z => IsZ z (total v) ⦄
  complete : ∀ (x : Slice zq.Zq) v z t, AreZ x.val v → 22 ≤ v.length → IsZ z t → code.complete x z ⦃ a => IsCols a (complete v t) ⦄

/-- **The code of rows computes polynomials through points**, on the laws of residues. -/
def Claim : Prop := Completes ∧ ∀ [Arith.Laws] [Quad.Laws], Laws
end Code
end Refine.GlazeLasting
