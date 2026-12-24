import Rust.MoulinMajority.Types
import MoulinHelped.Model.Selection
import MoulinHelped.Proof.Game.Field.Small
open Common MoulinMajority MoulinHelped
/-! # How the findings of the code are read as findings of the game

The code names the parties of one committee by the indices 1 to n, and an index is also the party's point. The game reads a
value as a pair mod P and mod q, where the code holds a column of one field. -/
noncomputable section
namespace Refine.Helped.Plan
open Classical Aeneas Aeneas.Std Finset moulin_majority
variable {G : Setup}

abbrev nums (l : List U8) : List ℕ := l.map (·.val)
/-- Indices of a committee of n parties, rising indices, and pairs of two indices with the low one first. -/
def Indexed (n : ℕ) (l : List U8) : Prop := ∀ s ∈ l, 1 ≤ s.val ∧ s.val ≤ n
def Rising (l : List U8) : Prop := (0 :: nums l).Pairwise (· < ·)
def Plain (n : ℕ) (l : List (U8 × U8)) : Prop := ∀ p ∈ l, 1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ n
/-- Committee ρ has n parties, one or more, a batch on it has t parties or more, and σ s is its party with the index s. -/
structure Committee (G : Setup) (ρ n t : ℕ) (σ : ℕ → Party G) : Prop where
  ok : G.Ok
  on : G.members ρ = (Icc 1 n).image σ
  point : ∀ s ∈ Icc 1 n, G.point (σ s) = s
  t : G.minBatch ρ = t
  pos : 1 ≤ n
variable (ρ : ℕ) (σ : ℕ → Party G)
def partiesOf (l : List U8) : List (Party G) := l.map fun s => σ s.val
def pairsOf (l : List (U8 × U8)) : List (Finset (Party G)) := l.map fun p => {σ p.1.val, σ p.2.val}

/-- The point of party s in a column on the parties S, with 0 in the other field. -/
def pointAt (S : List U8) (c : decode.Column) (s : ℕ) : Twin := match c with
  | .P v => (((v.val.map (·.val)).getD ((nums S).idxOf s) 0 : ℕ), 0)
  | .Q v => (0, ((v.val.map (·.val)).getD ((nums S).idxOf s) 0 : ℕ))
/-- A column holds count points, each below its modulus. -/
def Whole (count : ℕ) : decode.Column → Prop
  | .P v => v.val.length = count ∧ ∀ a ∈ v.val, a.val < Moulin.P
  | .Q v => v.val.length = count ∧ ∀ a ∈ v.val, a.val < q
/-- A misfit as the coordinator forms it, for a committee of n parties and degree f. -/
structure Formed (n f : ℕ) (m : decode.Misfit) : Prop where
  rising : Rising m.parties.val
  indexed : Indexed n m.parties.val
  degree : m.degree.val = f
  whole : ∀ c ∈ m.values.val, Whole m.parties.val.length c
/-- The misfit m reads the points x. Column j is value κ j up to a polynomial of degree at most f, which may fill the other
field. The columns keep the order of the values, and each value with no column fits. All misfits that are Formed on one list of parties and read x get one verdict. -/
def Reads (m : decode.Misfit) (x : Party G → Vals) : Prop := ∃ κ : ℕ → ℕ, StrictMono κ ∧
  (∀ j (h : j < m.values.val.length), ∃ w, ∀ s ∈ nums m.parties.val,
    x (σ s) (κ j) = pointAt m.parties.val m.values.val[j] s + curve (G.f ρ) w s) ∧
  ∀ k, (∀ j < m.values.val.length, κ j ≠ k) → (fit G.point (partiesOf σ m.parties.val).toFinset (G.f ρ) (x · k)).isSome
/-- The findings y of a batch whose holders are S stand for the game's Y. -/
structure Stands (n : ℕ) (S : List U8) (y : select.Findings) (Y : Finding G) : Prop where
  names : Y.blamed = partiesOf σ y.cheaters.val ∧ Indexed n y.cheaters.val
  pairs : Y.disputes = pairsOf σ y.disputes.val ∧ ∀ p ∈ y.disputes.val, p.1.val ∈ Icc 1 n ∧ p.2.val ∈ Icc 1 n ∧ p.1 ≠ p.2
  silent : Y.silent = partiesOf σ y.silent.val ∧ Indexed n y.silent.val ∧ y.silent.val.Nodup
  misfit : match y.misfit, Y.misfit with
    | none, none => True
    | some m, some x => m.parties.val = S ∧ Formed n (G.f ρ) m ∧ Reads ρ σ m x
    | _, _ => False
end Refine.Helped.Plan
