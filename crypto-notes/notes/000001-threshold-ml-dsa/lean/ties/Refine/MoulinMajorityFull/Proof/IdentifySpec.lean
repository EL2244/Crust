import Refine.MoulinMajorityFull.Proof.IdentifyArith
import MoulinMajority.Model.Selection
/-! # How the values of identify.rs stand for the game's, and the claims on identification

The code numbers the parties of one committee from 1 to n, and a party's number is its evaluation point. The game
reads a value as a pair of a value mod P and a value mod q, and the code holds columns of shares in one field each. A
misfit, the inconsistent list of the specification, holds one share of each value from each party, where some value
does not fit degree f. The claims compare identify with the game's blameByDecoding on misfits of the form Formed, and
do not show that the coordinator's code forms its misfits so. -/
open Common Moulin MoulinMajority
open moulin_majority_full.identify
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full
variable {G : Setup}

/-- In a valid setup, committee ρ has threshold t and n ≥ 1 parties at the points 1 to n, and σ s is its party at the
point s. -/
structure Committee (G : Setup) (ρ n t : ℕ) (σ : ℕ → Party G) : Prop where
  ok : G.Ok
  on : G.members ρ = (Icc 1 n).image σ
  point : ∀ s ∈ Icc 1 n, G.point (σ s) = s
  t : G.threshold ρ = t
  pos : 1 ≤ n
variable (ρ : ℕ) (σ : ℕ → Party G)
/-- The game's parties for a list of numbers. -/
def partiesOf (l : List U8) : List (Party G) := l.map fun s => σ s.val
/-- The game's pairs, as sets of parties, for a list of pairs of numbers. -/
def pairsOf (l : List (U8 × U8)) : List (Finset (Party G)) := l.map fun p => {σ p.1.val, σ p.2.val}

/-- The share of party s in a column on the parties S, as a pair with 0 in the half of the other modulus. It is 0 where
the column has no entry for s. -/
def shareAt (S : List U8) (c : Column) (s : ℕ) : Twin := match c with
  | .P v => (((v.val.map (·.val)).getD ((nums S).idxOf s) 0 : ℕ), 0)
  | .Q v => (0, ((v.val.map (·.val)).getD ((nums S).idxOf s) 0 : ℕ))
/-- The column holds count shares, each below its modulus. -/
def Whole (count : ℕ) : Column → Prop
  | .P v => v.val.length = count ∧ ∀ a ∈ v.val, a.val < Moulin.P
  | .Q v => v.val.length = count ∧ ∀ a ∈ v.val, a.val < q
/-- The parties of the misfit rise and belong to a committee of n parties, its degree is f, and each column holds one
reduced share for each party. -/
structure Formed (n f : ℕ) (m : Misfit) : Prop where
  rising : Rising m.parties.val
  indexed : Indexed n m.parties.val
  degree : m.degree.val = f
  whole : ∀ c ∈ m.values.val, Whole m.parties.val.length c
/-- The misfit m stands for the game's shares x. At the parties of m, column j is value κ j of x less a polynomial of
degree at most f, which may fill the other half of the pair. The map κ keeps the order, and each value with no column
fits degree f. -/
def Reads (m : Misfit) (x : Party G → Vals) : Prop := ∃ κ : ℕ → ℕ, StrictMono κ ∧
  (∀ j (h : j < m.values.val.length), ∃ w, ∀ s ∈ nums m.parties.val,
    x (σ s) (κ j) = shareAt m.parties.val m.values.val[j] s + curve (G.f ρ) w s) ∧
  ∀ k, (∀ j < m.values.val.length, κ j ≠ k) → (fit G.point (partiesOf σ m.parties.val).toFinset (G.f ρ) (x · k)).isSome
/-- The shares that a misfit holds as it stands: value k is column k, and 0 past the last column. -/
def sharesOf (m : Misfit) : Party G → Vals := fun i k => m.values.val[k]?.elim 0 (shareAt m.parties.val · (G.point i))

/-- The types Fp and Fq compute mod P and mod q, and their good values are those below the modulus. -/
structure Fields where
  P : Arith field.Fp.Insts.Moulin_majority_fullFieldScalar Fp
  Q : Arith field.Fq.Insts.Moulin_majority_fullFieldScalar Fq
  valP : ∀ a, P.val a = (a.val : Fp)
  valQ : ∀ a, Q.val a = (a.val : Fq)
  goodP : ∀ a, P.good a ↔ a.val < Moulin.P
  goodQ : ∀ a, Q.good a ↔ a.val < q

/-- The verdict r is that of the game's blameByDecoding for the selector p, the parties S, the shares x and the parties
blamed so far. It adds the same blamed parties in the same order, and its flag misfits is set just when a value stays
undecided. If narrow is set (the caller sets it where the set is the first t allowed parties) and it blames nobody,
its suspects are the parties off the polynomial that decodes the undecided value on all of S, if there is one. Else it
has none. -/
structure Identified (n : ℕ) (p : Selector G) (S : List (Party G)) (x : Party G → Vals) (named : List U8) (narrow : Bool)
    (r : Verdict) : Prop where
  names : partiesOf σ (named ++ r.cheaters.val) = (blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).1
  misfits : r.misfits = (blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).2.isSome
  suspects : partiesOf σ r.suspects.val = if narrow = true ∧ r.cheaters.val = [] then
    ((blameByDecoding ρ p S x (S.length + 1) (partiesOf σ named)).2.bind fun v => (MoulinMajority.decode ρ v S).map (off ρ v · S)).getD [] else []
  indexed : Indexed n r.cheaters.val ∧ Indexed n r.suspects.val
/-- On a committee at the points 1 to n, the translated identify returns the game's verdict for each formed misfit that
stands for the game's shares x (Reads). It needs that the parties blamed so far and the kept pairs belong to the
committee and do not repeat, each pair with its lower party first, and that these pairs are those that the selector
keeps. -/
def IdentifyMeets : Prop := ∀ (G : Setup) ρ n t (σ : ℕ → Party G) (m : Misfit) x (named : Slice U8) (pairs : Slice (U8 × U8))
  (narrow : Bool) (p : Selector G), Committee G ρ n t σ → Formed n (G.f ρ) m → Reads ρ σ m x → Indexed n named.val → named.val.Nodup →
  Plain n pairs.val → pairs.val.Nodup → p.matched = pairsOf σ pairs.val →
  identify m named pairs narrow ⦃ r => Identified ρ σ n p (partiesOf σ m.parties.val) x named.val narrow r ⦄
/-- A misfit whose parties do not rise from 1 or above, or that has a column of another length, gives the empty verdict. -/
def IdentifyRefuses : Prop := ∀ (m : Misfit) named pairs narrow,
  (¬ Rising m.parties.val ∨ ∃ c ∈ m.values.val, Column.len c ≠ ok (alloc.vec.Vec.len m.parties)) →
  identify m named pairs narrow ⦃ r => r.cheaters.val = [] ∧ r.misfits = false ∧ r.suspects.val = [] ⦄
end Refine.MoulinMajorityFull.Plan
