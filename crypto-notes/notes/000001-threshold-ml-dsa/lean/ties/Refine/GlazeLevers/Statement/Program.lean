import Refine.GlazeLevers.Statement.Layout
/-! # The program of a block (section 3 of specs/glaze-lasting-levers.md, over section 7 of specs/glaze-lasting.md)

Cells and the order of writes are those of the code, so the meaning lies in Statement/Honest, Weighed and Whole. Who adds the constants, and the block of a
record, are free here. Statement/Pool, Late and History bind them. -/
noncomputable section
namespace Refine.GlazeLevers
open Classical
open Glaze (F)
open GlazeLasting (need)
open GlazeLasting.Coin (low high oneHalf ending)
open _root_.Glaze.Lasting (root spareWeight)

namespace Layout
variable (L : Layout)
/-- The values that one coin opens in round r from 0, and the masks that have served before it. -/
def each (r : ℕ) : ℕ := if r < L.rounds then L.asked[r]! else 1
def served (r : ℕ) : ℕ := (L.asked.take r).sum
def weight (i : ℕ) : F := spareWeight 7 L.masks i
/-- The crosses of a coin, unit by unit and by rising s and t: the sources s < t, and the cell of the product of their bits. -/
def crosses : List (ℕ × ℕ × ℕ) := L.units.zipIdx.flatMap fun ((first, size), u) => (List.range size).flatMap fun a => (List.range' (a + 1) (size - (a + 1))).map fun b =>
  (first + a, first + b, if u = 0 then high (2 ^ a + 2 ^ b) else if u = 1 then low (2 ^ a + 2 ^ b) else first + b)

/-! ## One coin, on shares or on formulas

The atoms a are the sources, the masks, u, the constant 1, the squares of the masks and the crosses. q holds the opened squares and t the opened values. -/
def one : ℕ := L.squares + 1
def crossed : ℕ := L.one + 1 + L.masks
def atoms : ℕ := L.crossed + L.crosses.length
variable {M : Type} [AddCommGroup M] [Module F M] (far : ℕ) (a : ℕ → M) (q t : ℕ → F)
/-- The cell of the bit of source i. -/
def bitCell (i : ℕ) : ℕ := if i < L.chain then i else if i < L.chain + 3 then low (2 ^ (i - L.chain)) else high (2 ^ (i - L.chain - 3))
/-- The bits, the two empty products, and the products of two bits of a unit. -/
def start : ℕ → M :=
  let f (i : ℕ) : F := oneHalf * (root (q i))⁻¹
  let bits := (List.range L.sources).map fun i => (L.bitCell i, f i • a i + oneHalf • a L.one)
  let both := L.crosses.zipIdx.map fun ((s, t, cell), x) =>
    (cell, (oneHalf * oneHalf) • a L.one + (oneHalf * f s) • a s + (oneHalf * f t) • a t + (f s * f t) • a (L.crossed + x))
  (bits ++ [(low 0, a L.one), (high 0, a L.one)] ++ both).foldl (fun c x => Function.update c x.1 x.2) 0
/-- The products of round r, in their order. -/
def take (r : ℕ) (c : ℕ → M) : ℕ → M := ((Coin.rounds L.chain L.index L.tree far).getD r []).zipIdx.foldl (init := c) fun c (x, j) =>
  let m := L.served r + j
  Function.update c x.target ((oneHalf * t m * t m) • a L.one + t m • a (L.sources + m) + oneHalf • a (L.one + 1 + m) - oneHalf • GlazeLasting.Layout.value c x.squares)
/-- The formed cells before round r. -/
def cells : ℕ → ℕ → M | 0 => L.start a q | r + 1 => L.take far a t r (cells r)
/-- What opens in round r. After the last mask comes u. -/
def opens (r : ℕ) : List M :=
  let sums := if r < L.rounds then ((Coin.rounds L.chain L.index L.tree far).getD r []).map (·.sum) else [ending L.chain L.index]
  sums.zipIdx.map fun (s, j) => GlazeLasting.Layout.value (L.cells far a q t r) s - a (L.sources + L.served r + j)
/-- The formulas of t_0 to t_(n_m), as factors of the atoms. -/
def formulas : List (ℕ → F) := (List.range (L.rounds + 1)).flatMap (L.opens far (fun i => Pi.single i 1) q t)

/-- Where the squares of the sources of a block lie among the slots of all products, and the shares of the spare sums. -/
def squarePlaces (block : ℕ) : List ℕ := (List.range (L.per * L.sources)).map fun x => L.source (block * L.per + x / L.sources) (x % L.sources)
def spareSums (slots products : List F) : List F := (List.range (5 * L.groups)).map fun x =>
  ∑ i ∈ Finset.range L.squares, L.weight i * products[L.spare (x / 5) (x % 5) i]! - slots[L.spare (x / 5) (x % 5) L.squares]!
end Layout

/-! ## The program of a block at a party -/
/-- The public values of a block, coin by coin. Coin k of the pool has the place k mod K_b in its block. -/
structure Record where (squares opened : List F)
def Record.Fits (ρ : Record) (L : Layout) : Prop := ρ.squares.length = L.per * L.sources ∧ ρ.opened.length = L.per * (L.masks + 1)
def Record.q (ρ : Record) (L : Layout) (k i : ℕ) : F := ρ.squares[k % L.per * L.sources + i]!
def Record.t (ρ : Record) (L : Layout) (k j : ℕ) : F := ρ.opened[k % L.per * (L.masks + 1) + j]!
def Record.last (ρ : Record) (L : Layout) (k : ℕ) : F := ρ.t L k L.masks
structure Program where
  (L : Layout) (far block : ℕ) (slots products : List F) (least : Bool) (round : ℕ) (record : Record)
namespace Program
/-- C7 on the opened squares of the block. -/
def start (L : Layout) (far block : ℕ) (slots products : List F) (least : Bool) (opened : List F) : Except glaze_lasting.error.Abort Program := do
  need (opened.length = L.per * L.sources) .Form
  need (∀ x ∈ opened, x ≠ 0 ∧ IsSquare x) .Square
  pure ⟨L, far, block, slots, products, least, 0, opened, .replicate (L.per * (L.masks + 1)) 0⟩
variable (p : Program)
/-- Atom i of the coin at place w of the block. -/
def atom (w i : ℕ) : F :=
  let L := p.L; let k := p.block * L.per + w
  if i < L.one then p.slots[L.source k i]! else if i = L.one then (if p.least then 1 else 0)
  else if i < L.crossed then p.products[L.source k (L.sources + (i - L.one - 1))]!
  else let x := L.crosses[i - L.crossed]!; p.products[L.cross k x.1 x.2.1]!
/-- The shares that open next, with no pad. -/
def next : Option (List F) := if p.L.rounds < p.round then none else some <|
  (List.range p.L.per).flatMap fun w => p.L.opens p.far (p.atom w) (p.record.q p.L w) (p.record.t p.L w) p.round
/-- The sums of this round enter the record. -/
def take (sums : List F) : Program :=
  let L := p.L; let e := L.each p.round; let s := L.served p.round
  { p with round := p.round + 1, record := { p.record with
      opened := p.record.opened.mapIdx fun x v => let j := x % (L.masks + 1)
        if s ≤ j ∧ j < s + e then sums[x / (L.masks + 1) * e + (j - s)]! else v } }
end Program

end Refine.GlazeLevers
