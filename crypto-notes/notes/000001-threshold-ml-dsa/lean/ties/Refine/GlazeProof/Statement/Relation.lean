import Refine.GlazeProof.Statement.Input
/-! # The relation that a Glaze signer proves

The witness is a matrix over F of 146 rows and 16 columns. A block of the matrix starts a row and lists its entries row by
row. Parallel constraints hold in every column. Global constraints are equations on entries and on products of two entries
of one column. The numbers 1 to 8 are those of the header of relation.rs. -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset

/-! ## Where the witness lies -/

/-- A row and a column. -/
abbrev Place := ℕ × ℕ
/-- Entry i of the block that starts at this row. -/
def entry (first i : ℕ) : Place := (first + i / 16, i % 16)
/-- Digit k of a_t. Each of the four planes starts a row. -/
def aDigit (k t : ℕ) : Place := entry 0 (272 * k + t)
/-- The two indices (0, 1), the share of E (2) and the shares of mu (3 to 6). -/
def tail : ℕ → Place := entry 68
/-- kappa_0 to kappa_127. -/
def key : ℕ → Place := entry 69
/-- Five digits of kappa_0, then three for each other coefficient. -/
def keyDigit : ℕ → Place := entry 77
/-- The digits chosen after the toss. -/
def digit : ℕ → Place := entry 102
/-- The one-hot vectors J and J', and h' = J_31 J'. -/
def hotJ : ℕ → Place := entry 106
def hotJ' : ℕ → Place := entry 108
def hotH : ℕ → Place := entry 110
/-- k = (kappa c, varsigma), then the radius at 257. -/
def vecK : ℕ → Place := entry 112
/-- f = O a, then n1 at 257. -/
def vecF : ℕ → Place := entry 129
/-- The places of an opened leaf, in its order. -/
def leafPlaces : List Place :=
  (List.range 4).flatMap (fun k => (List.range 257).map (aDigit k)) ++ (List.range 7).map tail
/-- The places of the entries that a proof chooses after the toss, in the order in which it sends them. -/
def laterPlaces : List Place :=
  (List.range 59).map digit ++ (List.range 32).map hotJ ++ (List.range 32).map hotJ' ++ (List.range 32).map hotH ++
  (List.range 258).map vecK ++ (List.range 258).map vecF

/-! ## Parallel constraints -/

/-- Zero exactly at the balanced digits -4 to 4. -/
def isDigit (x : F) : F := x * (x ^ 2 - 1) * (x ^ 2 - 4) * (x ^ 2 - 9) * (x ^ 2 - 16)
/-- Each takes the values of the rows in one column: digits in the blocks of digits, bits in J and J', and h' zero where J'
is. -/
def parallels : List ((ℕ → F) → F) :=
  (List.range' 0 68 ++ List.range' 77 25 ++ List.range' 102 4).map (fun r v => isDigit (v r)) ++
  (List.range' 106 4).map (fun r v => v r * (v r - 1)) ++
  (List.range 2).map fun r v => v (110 + r) * (1 - v (108 + r))

/-! ## Global constraints -/

/-- Values at all places, with a weight for each column. The witness has weights one. The verifier reads the rows'
polynomials at a point, with the Lagrange polynomials of the columns as weights. -/
structure Reading where
  weight : ℕ → F
  value : Place → F
/-- An entry. -/
def Reading.one (r : Reading) (p : Place) : F := r.weight p.2 * r.value p
/-- The product of two entries of one column. -/
def Reading.two (r : Reading) (p q : Place) : F := r.weight p.2 * r.value p * r.value q
/-- The number that m digits of a block hold in base 9, from entry i on. -/
def Reading.digits (r : Reading) (block : ℕ → Place) (i m : ℕ) : F := ∑ k ∈ range m, 9 ^ k * r.one (block (i + k))
/-- a_t, from its digits. -/
def Reading.a (r : Reading) (t : ℕ) : F := ∑ k ∈ range 4, 9 ^ k * r.one (aDigit k t)
/-- Coefficient m of the self-adjoint element kappa. -/
def Reading.kappa (r : Reading) (m : ℕ) : F :=
  if m < 128 then r.one (key m) else if m = 128 then 0 else -r.one (key (256 - m))
/-- The end of the shell that J and h' name: shell t for J_t below the top, and shell 31 + u for h'_u. -/
def Reading.shellEnd (r : Reading) (ends : List ℕ) : F :=
  ∑ t ∈ range 31, (ends.getD t 0 : F) * r.one (hotJ t) + ∑ u ∈ range 32, (ends.getD (31 + u) 0 : F) * r.one (hotH u)
/-- The squared length of k. -/
def Reading.kk (r : Reading) : F := ∑ t ∈ range 257, r.two (vecK t) (vecK t)

/-- m balanced digits hold the integers from -half m to half m. -/
def half (m : ℕ) : ℤ := (9 ^ m - 1) / 2
/-- Coefficient t of X^m c modulo X^256 + 1. -/
def turned (c : List ℤ) (m t : ℕ) : ℤ := if m ≤ t then c.getD (t - m) 0 else -c.getD (t + 256 - m) 0
/-- The slack of the proved score: ten digits, and one digit of weight 99,514,690. -/
def slack : ℤ := half 10 + 4 * 99514690

/-- The equation form = target. -/
structure Global where
  form : Reading → F
  target : F

/-- The global constraints of a statement, in the order of their challenges. -/
def globals (s : Input) : List Global :=
  -- 1. kappa from its digits.
  (List.range 128).map (fun t => ⟨fun r => r.one (key t) -
    if t = 0 then r.digits keyDigit 0 5 else r.digits keyDigit (5 + 3 * (t - 1)) 3, 0⟩) ++
  -- 2. The norm of a.
  [⟨fun r => ∑ t ∈ range 257, ∑ k ∈ range 4, ∑ k' ∈ range 4, 9 ^ (k + k') * r.two (aDigit k t) (aDigit k' t) +
      r.digits digit 0 8, (4101 ^ 2 - half 8 : ℤ)⟩,
  -- 3. J and J' are one-hot at the shifted indices, and h' sums to J_31.
   ⟨fun r => ∑ t ∈ range 32, r.one (hotJ t), 1⟩,
   ⟨fun r => ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 0 0) % 32 : ℕ) * r.one (hotJ t) - r.one (tail 0), 0⟩,
   ⟨fun r => ∑ t ∈ range 32, r.one (hotJ' t), 1⟩,
   ⟨fun r => ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 1 0) % 32 : ℕ) * r.one (hotJ' t) - r.one (tail 1), 0⟩,
   ⟨fun r => ∑ u ∈ range 32, r.one (hotH u) - r.one (hotJ 31), 0⟩,
  -- 4. The radius lies in its shell.
   ⟨fun r => r.one (vecK 257) - r.shellEnd s.low - r.digits digit 8 4, half 4⟩,
   ⟨fun r => r.shellEnd s.high - r.one (vecK 257) - r.digits digit 12 4, half 4⟩] ++
  -- 5. kappa c, varsigma and the pad.
  (List.range 256).map (fun t => ⟨fun r => r.one (vecK t) - ∑ m ∈ range 256, turned s.challenge m t * r.kappa m, 0⟩) ++
  [⟨fun r => r.one (vecK 256) - r.digits digit 16 6, half 6⟩,
   ⟨fun r => -r.kk - r.digits digit 22 6, (half 6 - s.b ^ 2 : ℤ)⟩,
   ⟨fun r => r.kk + 2 * r.one (vecK 256) - r.digits digit 28 6, (half 6 + s.b ^ 2 : ℤ)⟩] ++
  -- 6. f = O a, and the cut of the inner product.
  (List.range 257).map (fun t => ⟨fun r => r.one (vecF t) - ∑ i ∈ range 257, s.rotation.getD (257 * t + i) 0 * r.a i, 0⟩) ++
  [⟨fun r => ∑ t ∈ range 257, r.two (vecK t) (vecF t) - 9 ^ 6 * r.one (vecF 257) - r.digits digit 42 6, 0⟩,
   ⟨fun r => r.one (vecF 257) - r.digits digit 34 8, 0⟩,
  -- 7. The score.
   ⟨fun r => s.m0 * r.two (vecK 257) (vecF 257) - r.one (tail 2) - r.digits digit 48 10 - 99514690 * r.one (digit 58),
      -s.sent - s.halfB2⟩] ++
  -- 8. The link.
  (List.range 4).map fun j => ⟨fun r => r.one (tail (3 + j)) + s.lambda.getD j 0 * r.one (tail 2), s.links.getD j 0⟩

/-- The matrix w meets all constraints of the statement s. -/
def Meets (s : Input) (w : Place → F) : Prop :=
  (∀ f ∈ parallels, ∀ c < 16, f (fun r => w (r, c)) = 0) ∧ ∀ g ∈ globals s, g.form ⟨1, w⟩ = g.target

/-- The lengths and ranges of a statement that the verifier tests first. -/
def WellFormed (s : Input) : Prop :=
  s.opened.length = 1035 ∧ s.rotation.length = 257 * 257 ∧ s.shifts.getD 0 0 < 32 ∧ s.shifts.getD 1 0 < 32 ∧
  (∀ c ∈ s.challenge, -1 ≤ c ∧ c ≤ 1) ∧ s.b < 2 ^ 16 ∧ s.m0 < 2 ^ 20

end Refine.Glaze.Argument
