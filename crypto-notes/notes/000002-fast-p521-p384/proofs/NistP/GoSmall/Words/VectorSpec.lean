import NistP.GoSmall.Words.Spec
import NistP.GoSmall.Asm.Units
/-! # The form of the statements on the Go text of the fields for vector code -/
namespace NistP.GoSmall.Words
open Isa NistP.GoSmall.Trace

variable (V : Vector) (p : ℕ)
/-- An array of n words gets the limbs of a number. -/
def Splits (n : ℕ) (x r : List W) : Prop := ∀ l a, x = l ++ a → l.length = n → Below 9 p a → V.Holds p V.cut (r.take V.planes) (val 64 a)
/-- The first nine words are the residue. -/
def Merges (n : ℕ) (a r : List W) : Prop := ∀ v, a.length = n → V.Holds p 16 (a.take V.planes) v → Below 9 p (r.take 9) ∧ (val 64 (r.take 9) : ZMod p) = v
/-- Two arrays of n words, a table of k entries of twice l words, and a digit that names one. -/
def Named (l n k : ℕ) (x : List W) : Prop := x.length = 2 * n + 2 * l * k + 1 ∧ (x.getD (2 * n + 2 * l * k) 0).toNat / 2 < k
/-- The arrays get the entry, the second with the sign of the digit. -/
def Enters (n len : ℕ) (x r : List W) : Prop := ∀ a t (d : W), x = a ++ t ++ [d] → a.length = 2 * n → t.length = len → ∀ y ≤ 1, ∀ v, V.Holds p V.stored (V.entry t 0 (d.toNat / 2) y) v →
  V.Holds p (if y = 1 then 16 else V.stored) ((r.drop (y * n)).take V.planes) (if y = 1 ∧ d.toNat % 2 = 1 then -v else v)
/-- From the words w of the space, a secret table: entry i is point order[i] of those from x and y on. -/
def Weaves (x y : ℕ) (order : List ℕ) (w r : List W) : Prop := r.length = 2 * V.planes * order.length ∧ ∀ i < order.length, ∀ z ≤ 1,
  V.entry r 1 i z = (inPlanes V.planes V.stride V.first ((if z = 1 then y else x) + order.getD i 0) 0).cells.map (w.getD · 0)
/-- The call of woven for planes, first x, first y and points: the space with what lies behind it is read, the table written. -/
def wovenSum (c : String) (e : ℕ × ℕ × ℕ × List ℕ) : Edge.Sym.Sum := ⟨s!"pairs.woven{c}_{e.2.1}_{e.2.2.1}_{e.2.2.2.length}@pairs{c}", [.arr 0 true false, .arr 1 false true],
  [⟨8, 8 * (12 * 1032 + 401), false⟩, ⟨8, 8 * (2 * e.1 * e.2.2.2.length), true⟩], false, false, 0, none⟩

end NistP.GoSmall.Words
