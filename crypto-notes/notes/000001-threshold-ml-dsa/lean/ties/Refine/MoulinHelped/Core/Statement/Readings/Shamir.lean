import Refine.MoulinHelped.Core.Statement.Readings.Fields
/-! # Interpolation and mixing on lists -/
noncomputable section
namespace Refine.Helped
open moulin_core
section
variable {K : Type} [Field K]
/-- The powers 1, e, ..., e^(n - 1), and the sum of the products of weights and values. -/
def powL (e : K) (n : ℕ) : List K := (List.range n).map (e ^ ·)
def weighL (w c : List K) : K := ((w.zip c).map fun p => p.1 * p.2).sum
/-- The points of these parties. -/
def numL (parties : List ℕ) : List K := parties.map (Nat.cast : ℕ → K)
/-- Value number g of each row of this length. -/
def colL (rows : List K) (length g : ℕ) : List K :=
  (List.range (rows.length / length)).map fun i => rows.getD (length * i + g) 0
/-- For each column g and each row r of weights, the weighed sum of the column goes to place across g + down r. -/
def mixL (rows : List K) (length : ℕ) (ws : List (List K)) (out : List K) (across down : ℕ) : List K :=
  (List.range length).foldl (fun o g => (List.range ws.length).foldl
    (fun o r => o.set (across * g + down * r) (weighL (ws.getD r []) (colL rows length g))) o) out
/-- The groups of f + 1 values, with a last group that may be shorter. -/
def groupsN (count f : ℕ) : ℕ := count / (f + 1) + if count % (f + 1) = 0 then 0 else 1
/-- At each point, the value of the polynomial whose coefficients are a group, for each group. -/
def symbolsL (vs ps : List K) (f : ℕ) : List K :=
  ps.flatMap fun p => (List.range (groupsN vs.length f)).map fun g =>
    weighL ((vs.drop ((f + 1) * g)).take (f + 1)) (powL p (f + 1))
variable [DecidableEq K]
/-- The Lagrange weight of the point a among ps at e, and all weights at e. -/
def wtL (ps : List K) (a e : K) : K :=
  ((ps.filter (· ≠ a)).map (e - ·)).prod * ((ps.filter (· ≠ a)).map (a - ·)).prod⁻¹
def lagrL (ps : List K) (e : K) : List K := ps.map fun a => wtL ps a e
end
variable {F : Type} {I : field.Scalar F} {m : ℕ}
/-- Each word is a good value. -/
def Goods (L : Laws I m) (l : List F) : Prop := ∀ x ∈ l, L.good x
end Refine.Helped
