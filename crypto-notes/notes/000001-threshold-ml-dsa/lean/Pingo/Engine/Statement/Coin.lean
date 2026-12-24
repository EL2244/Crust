import Pingo.Engine.Statement.Game
import Pingo.Coin.Statement.Coin

/-! # Pingo's engine: the circuit for the coin (Lemma C1 and Theorem C)

The places of one attempt, as Table 2 of proofs/pingo-coin.md and Table 7 of specs/pingo.md list them, for any number `T'` of active
signers, any length `n_E` of the chain and any word far for its last case. Each of the two tables has 61 places (`Cell`): the
products of cell bits, the runs of ones in five blocks, the rule of the first zero, and the digit. Then come the runs of ones of
the chain, the carries of the sum of the masks, and the thirteen open places.

`CoinCircuit` is Lemma C1 with the order of Lemma C3 (a) and the counts of section 7. `Realizes` is Theorem C for this circuit,
and `RealizesRows` for the rows of the design.

**Model.** Blocks and positions of cells are counted from 0, so `V b` and `P b` are `V_{b+1}` and `P_{b+1}` of proofs/pingo-coin.md. A wire
lists its terms, and a term that stands twice cancels. The tables and the coin are those of `Coin.Statement.Coin`. -/
noncomputable section
namespace Pingo.Engine
open Common

/-! ## One table -/

/-- The length `n_B` of a block of the 43 bits. -/
def blockLen (b : Fin 5) : ℕ := ![8, 8, 9, 9, 9] b

/-- The position of the first bit of a block among the 43 bits. -/
def blockStart (b : Fin 5) : ℕ := ![0, 8, 16, 25, 34] b

/-- Names of places of one table. Those that pass `valid` are places. -/
inductive CellName
  /-- The product of the cell bits that `x` names. -/
  | m (x : Fin 16)
  /-- The product of the first `s` fair bits of block `b`. -/
  | h (b : Fin 5) (s : Fin 10)
  /-- The bit of the threshold at the first zero of block `b`, or 0. -/
  | V (b : Fin 5)
  /-- The product of all fair bits of the blocks up to `b`. -/
  | P (b : Fin 5)
  /-- The bit that keeps the cell. -/
  | kp
  /-- Bit `e` of the digit. -/
  | J (e : Fin 4)
  deriving DecidableEq

/-- The number of bits that `x` names. -/
def weight16 (x : Fin 16) : ℕ := ((List.range 4).filter x.val.testBit).length

/-- The names that need a message: products of two or more bits, `V` past the first block, and `P` for the three middle blocks. -/
def CellName.valid : CellName → Bool
  | m x => 2 ≤ weight16 x
  | h b s => 2 ≤ s.val && s.val ≤ blockLen b
  | V b => 1 ≤ b.val
  | P b => 1 ≤ b.val && b.val ≤ 3
  | kp => true
  | J _ => true

/-- All names, in the order of the rows of the table. -/
def CellName.all : List CellName :=
  (List.finRange 16).map m ++ (List.finRange 5).flatMap (fun b => (List.finRange 10).map (h b)) ++ (List.finRange 5).map V ++
    (List.finRange 5).map P ++ [kp] ++ (List.finRange 4).map J

/-- The places of one table. -/
abbrev Cell := {c : CellName // c.valid}

/-- The places of one table, in the order of the rows. -/
def Cell.all : List Cell := CellName.all.filterMap fun c => if v : c.valid then some ⟨c, v⟩ else none

/-- The round of a place of a table. -/
def CellName.round : CellName → ℕ
  | m x => if weight16 x = 2 then 1 else 2
  | h _ s => s.val - 1
  | V b => blockLen b
  | P b => b.val + 7
  | kp => 11
  | J _ => 12

/-- Wires within one table. The drawn bits are the four bits of the cell and the 43 others. -/
abbrev Local := Wire (Fin 4 ⊕ Fin 43) Cell

/-- The shown value of a place. -/
def shownAt (c : CellName) : Local := if v : c.valid then [.shown ⟨c, v⟩] else []

/-- `m_x`: the constant 1, a cell bit, or a shown product. -/
def mWire (x : Fin 16) : Local :=
  if x = 0 then [.one] else if x = 1 then [.drawn (.inl 0)] else if x = 2 then [.drawn (.inl 1)]
  else if x = 4 then [.drawn (.inl 2)] else if x = 8 then [.drawn (.inl 3)] else shownAt (.m x)

/-- The first factor `y` of the product `m_x = m_y m_{x - y}`: the lowest bit of `x`, and 3 at `x = 15`. -/
def firstPart (x : Fin 16) : Fin 16 :=
  if x = 15 then 3 else if x.val.testBit 0 then 1 else if x.val.testBit 1 then 2 else if x.val.testBit 2 then 4 else 8

/-- The coefficient of `m_x` in the sum of products that gives `g` at all sixteen cells: the parity of `g` over the cells whose
bits lie within those of `x`. -/
def coefficient (g : Fin 16 → Bool) (x : Fin 16) : Bool :=
  ((List.finRange 16).filter fun y => y.val &&& x.val = y.val && g y).length % 2 = 1

/-- A function of the cell as a wire. -/
def cellWire (g : Fin 16 → Bool) : Local := ((List.finRange 16).filter (coefficient g)).flatMap mWire

/-- The fair bit at position `t` among the 43. -/
def fairWire (t : ℕ) : Local := if v : t < 43 then [.drawn (.inr ⟨t, v⟩)] else []

/-- `h_{b,s}`, with `h_{b,0} = 1` and `h_{b,1}` the first fair bit of the block. -/
def hWire (b : Fin 5) (s : ℕ) : Local :=
  if s = 0 then [.one] else if s = 1 then fairWire (blockStart b) else shownAt (.h b (Fin.ofNat 10 s))

/-- `P` of the blocks up to `b`, which for the first block is `h_{0,8}`. -/
def pWire (b : Fin 5) : Local := if b = 0 then hWire 0 8 else shownAt (.P b)

/-- The products `(h_{b,s-1} + h_{b,s}) ϑ_{b,s}` for `s` from 1 to `n_B`. The bit `ϑ` of the threshold is read from the highest. -/
def zeroProducts (t : Coin.Table) (b : Fin 5) : List (Local × Local) :=
  (List.range (blockLen b)).map fun s =>
    (hWire b s ++ hWire b (s + 1), cellWire fun c => (t.th c).testBit (42 - (blockStart b + s)))

/-- Bit `e` of the alias. -/
def aliasWire (t : Coin.Table) (e : Fin 4) : Local := cellWire fun c => (t.al c).val.testBit e

/-- The products of the form of a place of a table. -/
def CellName.prods (t : Coin.Table) : CellName → List (Local × Local)
  | m x => [(mWire (firstPart x), mWire (x - firstPart x))]
  | h b s => [(hWire b (s.val - 1), fairWire (blockStart b + s.val - 1))]
  | V b => zeroProducts t b
  | P b => [(pWire (b - 1), hWire b (blockLen b))]
  | kp => zeroProducts t 0 ++ [1, 2, 3, 4].map fun b => (pWire (b - 1), shownAt (V b))
  | J e => [(shownAt kp, .drawn (.inl e) :: aliasWire t e)]

/-- The linear part of the form of a place of a table. -/
def CellName.lin (t : Coin.Table) : CellName → Local
  | J e => aliasWire t e
  | _ => []

/-! ## The whole circuit -/

/-- `o_l`, the number of carries into column `l`. -/
def carries (T' : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => (T' + carries T' l) / 2

/-- The places of an attempt. -/
inductive Place (T' nE : ℕ)
  /-- A place of the table of `J₀` or `J₁`. -/
  | cell (tb : Fin 2) (c : Cell)
  /-- `q_{s+2}`, the product of the first `s + 2` bits of the chain. -/
  | q (s : Fin (nE - 1))
  /-- Carry `k` out of column `l`. -/
  | carry (l : Fin 12) (k : Fin (carries T' (l + 1)))
  /-- The open place `d_l`. -/
  | d (l : Fin 13)

/-- The fair bits of an attempt: 47 for each table, and those of the chain. -/
abbrev FairBit (nE : ℕ) := (Fin 2 × (Fin 4 ⊕ Fin 43)) ⊕ Fin nE

instance : Finite CellName := .of_surjective (fun i : Fin CellName.all.length => CellName.all[i]) fun c =>
  List.mem_iff_getElem.1 (show c ∈ CellName.all by cases c <;> simp [CellName.all]) |>.elim fun i h => h.elim fun k e => ⟨⟨i, k⟩, e⟩
instance {T' nE : ℕ} : Finite (Place T' nE) := .of_equiv _ (proxy_equiv% (Place T' nE))

section Whole
variable {T' nE : ℕ}

/-- Wires of the whole circuit. -/
abbrev Global (T' nE : ℕ) := Wire (In (FairBit nE) T') (Place T' nE)

/-- The table of a digit. -/
def tableOf (tb : Fin 2) : Coin.Table := if tb = 0 then Coin.low else Coin.high

/-- A wire of a table as a wire of the circuit. -/
def lift (tb : Fin 2) (w : Local) : Global T' nE := w.map fun
  | .one => .one
  | .drawn i => .drawn (.inl (.inl (tb, i)))
  | .shown c => .shown (.cell tb c)

/-- Bit `s` of the chain, counted from 0. -/
def chainWire (s : ℕ) : Global T' nE := if v : s < nE then [.drawn (.inl (.inr ⟨s, v⟩))] else []

/-- `q_s`, with `q₀ = 1` and `q₁` the first bit of the chain. -/
def qWire : ℕ → Global T' nE
  | 0 => [.one]
  | 1 => chainWire 0
  | s + 2 => if v : s < nE - 1 then [.shown (.q ⟨s, v⟩)] else []

/-- Bit `l` of `E`: the digits, and from bit 8 on the sums of `q_s + q_{s+1}` over the `s` with that bit, plus `q_{n_E}` if far has it. -/
def eWire (far l : ℕ) : Global T' nE :=
  if l < 4 then lift 0 (shownAt (.J (Fin.ofNat 4 l)))
  else if l < 8 then lift 1 (shownAt (.J (Fin.ofNat 4 l)))
  else ((List.range nE).filter (·.testBit (l - 8))).flatMap (fun s => qWire s ++ qWire (s + 1)) ++
    if (far / 256).testBit (l - 8) then qWire nE else []

/-- The carries out of column `l`, in the order made. -/
def carryWire (l : ℕ) : Global T' nE :=
  if v : l < 12 then (List.finRange _).map fun k => .shown (.carry ⟨l, v⟩ k) else []

/-- Column `l`: the bits `β_{a,l}` by slots, then the carries out of the column before. Its sum is `w_l`. -/
def column (l : Fin 13) : Global T' nE :=
  (List.finRange T').map (fun a => .drawn (.inr (a, l))) ++ if l.val = 0 then [] else carryWire (l.val - 1)

/-- Wire `i` of a list, or zero past its end. -/
def nth {α : Type} (w : List α) (i : ℕ) : List α := (w.drop i).take 1

namespace Place
/-- The round of a place. -/
def round : Place T' nE → ℕ
  | cell _ c => c.1.round
  | q s => s.val + 1
  | carry l _ => l.val + 1
  | d l => 13 + l.val

/-- The products of a form. For carry `k`, `u` sums the first `2k + 1` wires of the column, and `x`, `y` are the next two. -/
def prods (far : ℕ) : Place T' nE → List (Global T' nE × Global T' nE)
  | cell tb c => (c.1.prods (tableOf tb)).map fun t => (lift tb t.1, lift tb t.2)
  | q s => [(qWire (s.val + 1), chainWire (s.val + 1))]
  | carry l k =>
    let w := column l.castSucc
    [(w.take (2 * k.val + 1) ++ nth w (2 * k.val + 2), nth w (2 * k.val + 1) ++ nth w (2 * k.val + 2))]
  | d l => if l = 0 then [] else [(column (l - 1), eWire far (l.val - 1))]

/-- The linear part of a form, apart from the term with a public coefficient. -/
def lin (far : ℕ) : Place T' nE → Global T' nE
  | cell tb c => lift tb (c.1.lin (tableOf tb))
  | q _ => []
  | carry l k => nth (column l.castSucc) (2 * k.val + 2)
  | d l => column l ++ eWire far l ++ if l = 0 then [] else column (l - 1) ++ eWire far (l.val - 1)

/-- The term `d_{l-1} (w_{l-1} + E_{l-1})`, whose coefficient is the reply of the round before. -/
def scaled (far : ℕ) : Place T' nE → List (Place T' nE × Global T' nE)
  | d l => if l = 0 then [] else [(d (l - 1), column (l - 1) ++ eWire far (l.val - 1))]
  | _ => []

/-- All places in the order of the rows: the table of `J₀`, that of `J₁`, the chain, the carries and the open places. -/
def all (T' nE : ℕ) : List (Place T' nE) :=
  Cell.all.map (cell 0) ++ Cell.all.map (cell 1) ++ (List.finRange _).map q ++
    (List.finRange 12).flatMap (fun l => (List.finRange _).map (carry l)) ++ (List.finRange 13).map d
end Place

/-- The fair bits in the form that the definition of the coin reads. -/
def coinBits (r : FairBit nE → Bit) : Coin.CoinBits nE :=
  let digit (tb : Fin 2) : Coin.DigitBits := (fun i => r (.inl (tb, .inl i)) = 1, fun i => r (.inl (tb, .inr i)) = 1)
  ((digit 0, digit 1), fun s => r (.inr s) = 1)
end Whole

/-- The circuit for the coin. It sends round by round, and within a round in the order of the rows. -/
def coinCircuit (T' nE far : ℕ) : Circuit T' where
  Fair := FairBit nE
  P := Place T' nE
  places := Fintype.ofFinite _
  order := (List.range' 1 25).flatMap fun r => (Place.all T' nE).filter (·.round = r)
  round := Place.round
  depth := 25
  out := .d
  prods := Place.prods far
  lin := Place.lin far
  scaled := Place.scaled far
  coin r := Coin.coin nE far (coinBits r)

/-- **Lemma C1, with the order of Lemma C3 (a) and the counts.** For each number of active signers, each chain of at most 21
bits and each far of the form `256 K` with `K < 32`, the circuit has the three properties of `Circuit.Good`, and its coin has the
distribution of the design's coin. It has `2 (11 + 46 + 4) + (n_E - 1) + Σ o_l + 13` places, and `217 + n_E` products with one
more for each carry if the chain has a bit. The clause on the distribution reads the field `coin` alone. `Computes` ties it to
the places, modulo `2¹³`, which is all that leaves the functionality. -/
def CoinCircuit : Prop := ∀ T' nE K : ℕ, nE ≤ 21 → K < 32 →
  (coinCircuit T' nE (256 * K)).Good ∧ (coinCircuit T' nE (256 * K)).law = Coin.coinLaw nE (256 * K) ∧
  (coinCircuit T' nE (256 * K)).order.length = 2 * (11 + 46 + 4) + (nE - 1) + ∑ l ∈ Finset.Icc 1 12, carries T' l + 13 ∧
  (1 ≤ nE → (coinCircuit T' nE (256 * K)).products.length = 217 + nE + ∑ l ∈ Finset.Icc 1 12, carries T' l)

/-- **Theorem C.** The engine on the circuit for the coin realizes the functionality that draws the design's coins. Repeated
bytes and guessed seeds are not counted in the bound, and the work of the simulator is not claimed (`Statement.Game`). -/
def Realizes : Prop := ∀ (G : Setting) (nE K : ℕ), G.Ok → nE ≤ 21 → K < 32 → G.circ = coinCircuit G.T' nE (256 * K) →
  G.Close (Coin.coinLaw nE (256 * K))

/-- **Theorem C on the rows of the design,** with the chain and far of the row, for all sizes that meet `Ok`, and with the same limits. -/
def RealizesRows : Prop := ∀ r ∈ Coin.rows, ∀ G : Setting, G.Ok → G.circ = coinCircuit G.T' r.nE r.far → G.Close r.coinLaw

end Pingo.Engine
