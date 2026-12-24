import ExactSeeds.Prep.Statement.WiringSort
/-! # The straight-line program of a batch, written out

The program reads a *plan*, which holds the code, the sortings, the rounds and the counts of lines and parts, and it compiles to code.
A plan has no field for a matrix or a set of holders. But a design may choose its plan after them, the counts of lines for a
request are given functions at any cost, and only a witness fixes these first. The wiring reads public values in six ways: these counts, one digit of an opened top, whether a digit
line is kept, `lineOf`, `digitOf` and `Gives`. The last three are scans of the opened tops, which a party can tabulate once for a batch.
No claim counts this work.

The sizes are those of `Statement.Sized`, whose header compares them with the design. A party may skip the terms of a sum whose
coefficient is 0, and `Sparse` bounds the number of the others in sums of bits. Differences, new parts, vectors and ties are sums of
residues, and have no bound here. -/
namespace ExactSeeds.Prep
open Finset Batch Lines Wiring
open scoped BigOperators

/-- What the program reads of a design, with the numbers of lines and parts that it builds. -/
structure Plan (N : ℕ) where
  G : Batch.Program N
  (M k n : ℕ)
  ι : Type
  [same : DecidableEq ι]
  chain : ℕ → Chain ι
  T : Times
  lines : Stock → ℕ
  parts : Part → ℕ
attribute [local instance] Plan.same
deriving instance DecidableEq for Stock

namespace Plan
variable {N : ℕ} (p : Plan N)
/-- The public values are the request and the openings so far. -/
abbrev View (N : ℕ) := BatchReq N × Opened
abbrev Bits := Row (View N) (In p.n p.ι)
abbrev Sum := Wire (View N) (In p.n p.ι)
def allParts : List Part := [.low, .kept, .fresh]
def allUses : List Use := allParts ×ˢ [false, true]
def allStocks : List Stock := .nonce :: .round :: (allUses.map .digit ++ allParts.map .mask)
/-- The kept line of rank `t` among `n` lines. The next four definitions are `lineAt`, `digitAt`, `Fills` and `Gives` of `Statement.Batch`, with
this scan. -/
def scan (n : ℕ) (keep : ℕ → Bool) (t : ℕ) : Option ℕ := ((List.range n).filter keep)[t]?
def lineOf (v : View N) (P : Part) (i t : ℕ) : Option ℕ :=
  if i < made v.1 P ∧ t < P.width * P.height then scan (p.G.lines v.1) (v.2.top · ≠ 0) (first v.1 P i + t) else none
def digitOf (v : View N) (u : Use) (i j : ℕ) : Option ℕ := if i < made v.1 u.1 ∧ j < (p.G.lay u.1).slots then
  scan (p.G.digits v.1 u) (v.2.digit u · ≠ none) ((p.G.lay u.1).slots * i + j) else none
abbrev Fills (v : View N) (P : Part) (i : ℕ) : Prop := i < made v.1 P ∧
  (∀ s, ∀ j < (p.G.lay P).slots, p.digitOf v (P, s) i j ≠ none) ∧ (P ≠ .low → ∀ t < P.width * P.height, p.lineOf v P i t ≠ none)
abbrev Gives (v : View N) (P : Part) (i : ℕ) : Prop := p.Fills v P i ∧ (P = .low →
  ((v.1.attempts.getD i default).1.1 = 0 → p.Fills v .kept (v.1.attempts.getD i default).1.2) ∧
  ((v.1.attempts.getD i default).2.1 = 0 → p.Fills v .fresh (v.1.attempts.getD i default).2.2))
/-- The entered bits of column `d` in group `g` of a stock. -/
def column (s : Stock) (g : ℕ) (d : p.ι) : p.Bits := fun i =>
  if h : g < p.n ∧ i < 23 then .input (p.T.enter s.family) ((s, ⟨g, h.1⟩, d), ⟨i, h.2⟩) else 0
/-- The digits of all lines. -/
def lined : Build (View N) (In p.n p.ι) (Stock → ℕ → p.Bits) := do
  let a ← each (fun s => upTo ((p.lines s + p.M - 1) / p.M) fun g =>
    chains ((List.range p.M).map p.chain) s.width (p.column s g)) allStocks
  pure fun s l => a s (l / p.M) (p.chain l)
variable (line : Stock → ℕ → p.Bits) (nonce : ℕ → p.Bits × p.Sum) (ten : Use → ℕ → p.Bits)
/-- Place `t` of part `i`. An attempt rounds its line. A part of a nonce takes the digits of the kept line that the tops name. -/
def spot (P : Part) (i t : ℕ) : Build (View N) (In p.n p.ι) (Spot (View N) (In p.n p.ι)) :=
  if P = .low then rounding p.k (line .round (1536 * i + t)) else do
    let kept (v : View N) := p.lineOf v P i t
    let x : p.Bits := fun e => .route (p.T.top + 2) (p.lines .nonce) kept fun l => (nonce l).1 e
    let f ← agrees x 9 10
    pure ⟨f.when (p.T.top + 2) (kept · ≠ none), fun e => if e < 9 then x e else if e = 10 then x 19 else 0, 0⟩
/-- The places and slots of a part. -/
abbrev Made := (ℕ → Spot (View N) (In p.n p.ι)) × (ℕ → Wiring.Slot (View N) (In p.n p.ι))
def part (P : Part) (i : ℕ) : Build (View N) (In p.n p.ι) p.Made := do
  let x ← upTo (P.width * P.height) (p.spot line nonce P i)
  let s ← slots (p.G.lay P) (P = .low) (fun t => (x t).flag) (fun t => (x t).pay) fun j => line (.mask P) ((p.G.lay P).slots * i + j)
  pure (x, s)
variable (made : Part → ℕ → p.Made)
/-- The sums that open. -/
def opens : Opening p.n → p.Sum
  | .top l e => if l < p.lines .nonce then .when 0 (fun v => l < p.G.lines v.1) (if e = 0 then (nonce l).2 else
      line .nonce l (20 + e) + (line .nonce l (19 + e)).when (p.T.top + (e - 1)) fun v => bit (v.2.top l) (e - 1) = 0) else 0
  | .high u l e => if l < p.lines (.digit u) then (ten u l (6 + e)).when 0 fun v => l < p.G.digits v.1 u else 0
  | .mid u l e => if l < p.lines (.digit u) ∧ e < 6 - u.bits then
      (ten u l (u.bits + e)).when p.T.high fun v => v.2.digit u l ≠ none else 0
  | .theta u l e => let J := (p.G.lay u.1).slots
    if l / J < p.parts u.1 ∧ e < u.bits then
      .route p.T.high (p.lines (.digit u)) (fun v => p.digitOf v u (l / J) (l % J)) fun l' =>
        ((made u.1 (l / J)).2 (l % J)).place (u.shift + e) + ten u l' e else 0
/-- The wire, if part `i` gives output, and else 0. -/
def given (P : Part) (i : ℕ) (a : p.Sum) : p.Sum :=
  if i < p.parts P then a.when (max (p.T.top + 2) p.T.high) fun v => p.Gives v P i else 0
/-- The outputs in bits. -/
def gives : Out p.n → p.Sum
  | .w1 l e => p.given .low (l / 1536) (((made .low (l / 1536)).1 (l % 1536)).w1 e)
  | .table P l high k => let J := (p.G.lay P).slots; let x := (made P (l / J)).2 (l % J)
    p.given P (l / J) (if high then x.high k else below 32 x.low k)
  | .lam P l => let J := (p.G.lay P).slots; p.given P (l / J) ((made P (l / J)).2 (l % J)).lam
  | _ => 0
/-- **The program of a batch.** -/
def batch : Build (View N) (In p.n p.ι) ((Opening p.n → p.Sum) × (Out p.n → p.Sum)) := do
  let line ← p.lined
  let nonce ← upTo (p.lines .nonce) fun l => foldLarge (line .nonce l)
  let ten ← each (fun u => upTo (p.lines (.digit u)) fun l => foldSmall (line (.digit u) l)) allUses
  let made ← each (fun P => upTo (p.parts P) (p.part line nonce P)) allParts
  pure (p.opens line nonce ten made, p.gives made)
/-- Its sums and its gates. -/
@[irreducible] def run := p.batch 0
abbrev Nodes := Node p.run.2 p.T.depth
def lin (r : BatchReq N) (w : p.Sum) : Lin (In p.n p.ι ⊕ p.Nodes) := ⟨fun o => w.coef (r, o), fun o => w.const (r, o)⟩
end Plan

noncomputable section
namespace Design
open Classical
variable {N : ℕ} (D : Design N) (b : Stock → ℕ)
@[reducible] def plan : Plan N := ⟨D.batch, D.M, D.k, D.n, D.ι, fun l => D.chain l, Sizes.schedule D.k D.sortRounds, b, D.parts b⟩
/-- The design with the written program for `b s` lines in stock `s`. -/
@[reducible] def written : Design N :=
  { D with
    times := (D.plan b).T, Node := (D.plan b).Nodes, nodes := inferInstance, round := fun x => (D.plan b).run.2[x.1].round
    prods := fun r x => (D.plan b).run.2[x.1].prods.map fun t => ((D.plan b).lin r t.1, (D.plan b).lin r t.2)
    lin := fun r x => (D.plan b).lin r (D.plan b).run.2[x.1].lin
    opens := fun r y => (D.plan b).lin r ((D.plan b).run.1.1 y), gives := fun r y => (D.plan b).lin r ((D.plan b).run.1.2 y) }
/-- Each request that fits has at most `b s` lines in stock `s`, the lines of the rounding serve all attempts that are built, and each
request that fits makes the parts that are built at most. So fewer `b` are covered than in `Sized`. -/
def Whole : Prop := D.Within b ∧ 1536 * D.parts b .low ≤ b .round ∧ ∀ r, (∀ s, D.count r s ≤ D.n) → ∀ P, made r P ≤ D.parts b P
/-- The number of coefficients that are not 0. -/
def reads {α : Type} [Fintype α] (x : Lin α) (o : Opened) : ℕ := #{y | x.coef o y ≠ 0}
/-- On all public values, each factor and each linear part of a node has at most `B` terms, and each sum of bits that opens or
goes out `B'`. -/
def Sparse (B B' : ℕ) : Prop := ∀ r o,
  (∀ x, reads (D.lin r x) o ≤ B ∧ ∀ t ∈ D.prods r x, reads t.1 o ≤ B ∧ reads t.2 o ≤ B) ∧
  (∀ y, reads (D.opens r y) o ≤ B') ∧ ∀ y, reads (D.gives r y) o ≤ B'
/-- The bounds on terms, for digits of lines with at most `L` terms. -/
def Thin (L B B' : ℕ) : Prop := (∀ i, terms (D.chain i) ≤ L) ∧ 4 * L + 11 ≤ B ∧ 72 ≤ B ∧ ∀ P, let T := D.lay P
  19 * T.block ≤ B ∧ 3 * spread T + 13 ≤ B ∧ (2 * T.size + 24) * spread T + 3 * L + 106 ≤ B'

/-- **The written program computes the forms,** for each setting, code within the bounds on `Q`, sorting and count of lines that is `Whole`, in the rounds
and within the size of `Sized`, and within each pair of bounds on the terms in sums of bits that meets `Thin`. The size holds for the whole list of gates too. -/
def Written : Prop := ∀ (N : ℕ) (D : Design N) (b : Stock → ℕ) (L B B' : ℕ), D.Narrow → D.Whole b → D.Thin L B B' →
  let W := D.written b
  (W.times.Ok ∧ W.times.tied + 4 ≤ W.times.depth ∧ ∀ x, 1 ≤ W.round x ∧ W.round x ≤ W.times.depth) ∧ W.Computes ∧
    (Fintype.card W.Node ≤ (D.size b).1 ∧ ∀ r, ∑ x, (W.prods r x).length ≤ (D.size b).2) ∧ W.Sparse B B' ∧
    (D.plan b).run.2.length ≤ (D.size b).1 ∧ ((D.plan b).run.2.map (·.prods.length)).sum ≤ (D.size b).2
end Design
end
end ExactSeeds.Prep
