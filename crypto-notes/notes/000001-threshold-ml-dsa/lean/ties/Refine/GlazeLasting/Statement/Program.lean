import Refine.GlazeLasting.Statement.Claim
import Glaze.Lasting.Statement.Lane
import Glaze.Joined.Statement.Line
/-! # Layout and program of a pool (section 7 of specs/glaze-lasting.md, section 4 of specs/glaze-squares.md with no Cross) -/
noncomputable section
namespace Refine.GlazeLasting
open Classical
open Glaze (F)
open _root_.Glaze.Lasting (root spareWeight)

/-- Numbers of cells or slots, each with a factor. -/
abbrev Terms := List (ℕ × F)

/-! ## The products of a coin

Formed cells have numbers: entry i of the chain is i, and the products of low and of high bits and the terms follow. Term 0 is the join. -/
namespace Coin
def low (S : ℕ) : ℕ := 23 + S
def high (S : ℕ) : ℕ := 31 + S
def term (I : ℕ) : ℕ := 47 + I
/-- Times(x, y; x2, y2): the sum x + y, the sum x2 + y2, and the cell of the result. -/
structure Times where (sum squares : Terms) (target : ℕ)
def and (x y target : ℕ) : Times := ⟨[(x, 1), (y, 1)], [(x, 1), (y, 1)], target⟩
/-- The cell x, and the cells from first on with the factors c. -/
def along (x first : ℕ) (c : List F) : Terms := (x, 1) :: c.zipIdx.map fun (f, i) => (first + i, f)
def ln2 : F := 3 * 2 ^ 37
def oneHalf : F := 2⁻¹
/-- The signed sum of f over the subsets of S, for sets of e bits. -/
def hat (e : ℕ) (f : ℕ → F) (S : ℕ) : F :=
  ∑ T ∈ Finset.range (2 ^ e), if T &&& S = T then (-1) ^ ((List.range e).filter fun i => S.testBit i ∧ ¬ T.testBit i).length * f T else 0
def comb (d : ℕ) : List ℕ := if d = 6 then Glaze.Game.Joined.shortComb else Glaze.combIntegers
/-- The factors of F_I (power 1) and of F2_I (power 2) on the products of high bits. -/
def form (d I power : ℕ) : List F :=
  (List.range (2 ^ (d - 3))).map (hat (d - 3) fun h => hat 3 (fun l => ((comb d)[l + 8 * h]! : ℕ)) I ^ power)
def half (n : ℕ) : ℕ := (n + 1) / 2
def gamma (n far i : ℕ) : F := if half n + i = n then far - half n * ln2 else i * ln2
/-- The factors of U (power 1) and of U2 (power 2) on the entries of the upper half. -/
def upper (n far power : ℕ) : List F := (List.range (n - half n)).map fun i => gamma n far (i + 1) ^ power - gamma n far i ^ power
def joinRound (n : ℕ) (tree : Bool) : ℕ := if tree then (half n - 1).log2 + 2 else half n
/-- Line 1, for the half of len entries from entry a on. -/
def chained (tree : Bool) (r a len : ℕ) : List Times := (List.range' 1 (len - 1)).flatMap fun i =>
  if tree then (if i.testBit (r - 1) then [and (a + (i >>> (r - 1) <<< (r - 1)) - 1) (a + i) (a + i)] else [])
  else if i = r then [and (a + i - 1) (a + i) (a + i)] else []
/-- Lines 3 to 7. A triple names a set and its two factors. -/
def points (d r : ℕ) : List Times :=
  let on (cell : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) : List Times := l.map fun (S, x, y) => and (cell x) (cell y) (cell S)
  let pairs := [(3, 2, 1), (5, 4, 1), (6, 4, 2), (9, 8, 1), (10, 8, 2), (12, 8, 4)]
  if r = 1 then on low (pairs.take 3) ++ on high (pairs.take (if d = 6 then 3 else 6))
  else if r = 2 then on low [(7, 3, 4)] ++ on high ([(7, 4, 3), (11, 8, 3), (13, 8, 5), (14, 8, 6), (15, 5, 10)].take (if d = 6 then 1 else 5))
  else if r = 3 then (List.range' 1 7).map fun I => ⟨along (low I) (high 0) (form d I 1), along (low I) (high 0) (form d I 2), term I⟩
  else []
/-- The products of round r, from 1. -/
def products (n d : ℕ) (tree : Bool) (far r : ℕ) : List Times :=
  chained tree r 0 (half n) ++ chained tree r (half n) (n - half n) ++
    (if r = joinRound n tree then [⟨along (half n - 1) (half n) (upper n far 1), along (half n - 1) (half n) (upper n far 2), term 0⟩] else []) ++ points d r
def rounds (n d : ℕ) (tree : Bool) (far : ℕ) : List (List Times) := (List.range' 1 (max (joinRound n tree) 3)).map (products n d tree far)
/-- E. -/
def ending (n d : ℕ) : Terms :=
  along (term 0) (high 0) (form d 0 1) ++ (List.range (half n)).map (·, ln2) ++ (List.range' 1 7).map fun I => (term I, 1)
end Coin

/-! ## The layout -/
structure Layout where (per blocks groups chain index : ℕ) (tree : Bool)
namespace Layout
variable (L : Layout)
/-- The masks that each round takes from a coin. -/
def asked : List ℕ := (Coin.rounds L.chain L.index L.tree 0).map List.length
def masks : ℕ := L.asked.sum
def rounds : ℕ := L.asked.length
def coins : ℕ := L.per * L.blocks
def sources : ℕ := L.chain + L.index
def squares : ℕ := L.sources + L.masks
def source (k i : ℕ) : ℕ := k * (L.squares + 1) + i
def mask (k m : ℕ) : ℕ := L.source k (L.sources + m)
def plain (k : ℕ) : ℕ := L.source k L.squares
def mu (b j : ℕ) : ℕ := L.source L.coins (4 * b + j)
/-- Spare slot i of a lane. The slot u' has the number i = n_q. -/
def spare (group lane i : ℕ) : ℕ := L.mu L.blocks ((5 * group + lane) * (L.squares + 1) + i)
def used : ℕ := L.spare L.groups 0 0
def Fits : Prop := 1 ≤ L.per ∧ 1 ≤ L.blocks ∧ 1 ≤ L.groups ∧ L.groups ≤ 64 ∧ 4 ≤ L.chain ∧ L.chain ≤ 23 ∧ (L.index = 6 ∨ L.index = 7) ∧
  L.used ≤ 16384 ∧ L.masks / 2 ≤ L.sources
/-- The layout for a comb of so many points, if it keeps the caps. -/
def of (per blocks groups chain comb : ℕ) (tree : Bool) : Option Layout :=
  let L : Layout := ⟨per, blocks, groups, chain, comb.log2, tree⟩
  if (comb = 128 ∨ comb = 64) ∧ L.Fits then some L else none
/-- For each slot, up to a multiple of 256, whether its square opens. -/
def opened : List Bool := (List.range ((L.used + 255) / 256 * 256)).map fun x => decide (∃ k < L.coins, ∃ i < L.sources, x = L.source k i)
/-- The values that one coin opens in round r from 0, and all that the round opens. -/
def each (r : ℕ) : ℕ := if r < L.rounds then L.asked[r]! else 1
def openings (r : ℕ) : ℕ := L.coins * L.each r + if r = 0 then 5 * L.groups else 0
/-- The masks that have served before round r. -/
def served (r : ℕ) : ℕ := (L.asked.take r).sum
def weight (i : ℕ) : F := spareWeight 7 L.masks i

/-! ## One coin, on shares or on formulas

The atoms a are the sources, the masks, u, the constant 1 and the squares of the masks. q holds the opened squares and t the opened values. -/
def one : ℕ := L.squares + 1
def atoms : ℕ := L.one + 1 + L.masks
variable {M : Type} [AddCommGroup M] [Module F M] (far : ℕ) (a : ℕ → M) (q t : ℕ → F)
def value (c : ℕ → M) (s : Terms) : M := (s.map fun x => x.2 • c x.1).sum
/-- The cell of the bit of source i. -/
def bitCell (i : ℕ) : ℕ := if i < L.chain then i else if i < L.chain + 3 then Coin.low (2 ^ (i - L.chain)) else Coin.high (2 ^ (i - L.chain - 3))
def start : ℕ → M :=
  let bits := (List.range L.sources).map fun i => (L.bitCell i, (Coin.oneHalf * (root (q i))⁻¹) • a i + Coin.oneHalf • a L.one)
  (bits ++ [(Coin.low 0, a L.one), (Coin.high 0, a L.one)]).foldl (fun c x => Function.update c x.1 x.2) 0
/-- The products of round r + 1, in their order. -/
def take (r : ℕ) (c : ℕ → M) : ℕ → M := ((Coin.rounds L.chain L.index L.tree far).getD r []).zipIdx.foldl (init := c) fun c (x, j) =>
  let m := L.served r + j
  Function.update c x.target ((Coin.oneHalf * t m * t m) • a L.one + t m • a (L.sources + m) + Coin.oneHalf • a (L.one + 1 + m) - Coin.oneHalf • value c x.squares)
/-- The formed cells before round r + 1. -/
def cells : ℕ → ℕ → M | 0 => L.start a q | r + 1 => L.take far a t r (cells r)
/-- What opens in round r + 1. After the last mask comes u. -/
def opens (r : ℕ) : List M :=
  let sums := if r < L.rounds then ((Coin.rounds L.chain L.index L.tree far).getD r []).map (·.sum) else [Coin.ending L.chain L.index]
  sums.zipIdx.map fun (s, j) => value (L.cells far a q t r) s - a (L.sources + L.served r + j)
/-- The formulas of t_0 to t_(n_m), as factors of the atoms. -/
def formulas : List (ℕ → F) := (List.range (L.rounds + 1)).flatMap (L.opens far (fun i => Pi.single i 1) q t)
end Layout

/-- **The products of a round read the values from before the round.** No product reads the target of an earlier product of its round. -/
def Coin.Apart : Prop := ∀ (L : Layout) (far : ℕ), L.Fits → ∀ w ∈ Coin.rounds L.chain L.index L.tree far,
  w.Pairwise fun x y => ∀ s ∈ y.sum ++ y.squares, s.1 ≠ x.target

/-! ## The program at a party -/
/-- The public values: opened squares and opened values coin by coin, and the spare sums. -/
structure Record where (squares opened spare : List F)
def Record.Fits (ρ : Record) (L : Layout) : Prop :=
  ρ.squares.length = L.coins * L.sources ∧ ρ.opened.length = L.coins * (L.masks + 1) ∧ ρ.spare.length = 5 * L.groups
def Record.q (ρ : Record) (L : Layout) (k i : ℕ) : F := ρ.squares[k * L.sources + i]!
def Record.t (ρ : Record) (L : Layout) (k j : ℕ) : F := ρ.opened[k * (L.masks + 1) + j]!
def Record.last (ρ : Record) (L : Layout) (k : ℕ) : F := ρ.t L k L.masks
structure Program where
  (L : Layout) (far : ℕ) (slots squares : List F) (least : Bool) (round : ℕ) (record : Record)
namespace Program
/-- C7 on the opened squares. -/
def start (L : Layout) (far : ℕ) (slots squares : List F) (least : Bool) (opened : List F) : Except glaze_lasting.error.Abort Program := do
  need (opened.length = L.coins * L.sources) .Form
  need (∀ x ∈ opened, x ≠ 0 ∧ IsSquare x) .Square
  pure ⟨L, far, slots, squares, least, 0, opened, .replicate (L.coins * (L.masks + 1)) 0, .replicate (5 * L.groups) 0⟩
variable (p : Program)
def atom (k i : ℕ) : F :=
  if i < p.L.one then p.slots[p.L.source k i]! else if i = p.L.one then (if p.least then 1 else 0) else p.squares[p.L.mask k (i - p.L.one - 1)]!
def spareSums : List F := (List.range (5 * p.L.groups)).map fun x =>
  ∑ i ∈ Finset.range p.L.squares, p.L.weight i * p.squares[p.L.spare (x / 5) (x % 5) i]! - p.slots[p.L.spare (x / 5) (x % 5) p.L.squares]!
/-- The shares that open next, with no pad. -/
def next : Option (List F) := if p.L.rounds < p.round then none else some <|
  (List.range p.L.coins).flatMap (fun k => p.L.opens p.far (p.atom k) (p.record.q p.L k) (p.record.t p.L k) p.round) ++
    if p.round = 0 then p.spareSums else []
/-- The sums of this round enter the record. -/
def take (sums : List F) : Program :=
  let L := p.L; let e := L.each p.round; let s := L.served p.round
  { p with round := p.round + 1, record := { p.record with
      opened := p.record.opened.mapIdx fun x v => let j := x % (L.masks + 1)
        if s ≤ j ∧ j < s + e then sums[x / (L.masks + 1) * e + (j - s)]! else v
      spare := if p.round = 0 then sums.drop (L.coins * e) else p.record.spare } }
end Program

end Refine.GlazeLasting
