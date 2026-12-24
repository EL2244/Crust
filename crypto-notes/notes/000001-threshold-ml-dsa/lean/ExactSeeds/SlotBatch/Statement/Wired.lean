import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.Prep.Statement.Written
/-! # The straight-line program of a batch on slots, written out

This is `Prep.Statement.Written` under the rule of `Statement.Table`. Each slot has a list of gates of its own, for its groups of lines, its lines and its
parts, and a wire of a slot is read on the entered bits and nodes of this slot. The program reads a *plan*, which has no field for a matrix or a set of
holders, and it compiles to code. Kept lines reach their places by scans of the opened tops, stock by stock. The digits of `w₁` are gates.

**Limits.** The counts of lines for a request, the slots, the positions of lines and the joint numbering of digit lines are fields of the plan, given as
functions at any cost. A design may choose its plan after the matrix and the holders, and only a witness fixes it first. It takes the numbering from `Batch.joint`, which orders the six uses by choice. No claim counts the work of the scans. Each request keeps all
nodes, and no product is joined for the check. This is not the program of the specification. -/
namespace ExactSeeds.SlotBatch.Prep
open Finset Batch Lines
open ExactSeeds.Prep.Wiring
open ExactSeeds.Prep.Plan (allParts allUses allStocks scan)
open Sorter (Layout)
open scoped BigOperators

/-- Steps 3 and 4 of the rounding, with the four digits of `w₁` kept in place of `z` and three borrows. -/
def lastSteps {V A : Type} (x : ExactSeeds.Prep.Wiring.Mid V A) : Build V A (Spot V A) := do
  let j ← mul x.σ (x.H0 + x.β)
  let g ← gate [(x.H0, x.β), (x.t0, 1 + x.H0 + x.β)]
  let flag ← mul x.eq (1 + x.H0 + g + j)
  let w₀ ← gate [(flag, j)] (x.l 0)
  let w₁ ← gate [(w₀, 1 + x.l 0)] (x.l 1)
  let w₂ ← gate [(w₁, 1 + x.l 1)] (x.l 2)
  let w₃ ← gate [(w₂, 1 + x.l 2)] (x.l 3)
  let b ← mul w₃ (1 + x.l 3)
  pure ⟨flag, fun i => if i < 9 then x.l (4 + i) else if i = 9 then b else if i = 10 then x.σ + j else 0, row [w₀, w₁, w₂, w₃]⟩
/-- `Batch.byStock`, as a scan. -/
def stocked {J C : Type} [DecidableEq J] [DecidableEq C] (order : List J) (want : J → C) (stock : ℕ → C) (n : ℕ) (keep : ℕ → Bool) (j : J) :
    Option ℕ :=
  if j ∈ order then scan n (fun l => keep l ∧ stock l = want j) ((order.filter fun i => want i = want j).idxOf j) else none

/-- What the program reads of a design and its rule, with the numbers `most` of lines that it builds. -/
structure Plan (N : ℕ) where
  (M k n : ℕ)
  (ι σ : Type)
  [same : DecidableEq ι] [one : DecidableEq σ]
  chain : ℕ → Chain ι
  T : Times
  lay : Part → Layout
  lines : BatchReq N → ℕ
  digits : BatchReq N → Use → ℕ
  most : Stock → ℕ
  spot : Stock → ℕ → ℕ
  joint : ℕ → Use × ℕ
  first : σ
  group : Stock → ℕ → σ
  part : Part → ℕ → σ
  test : BatchReq N → Part → ℕ → ℕ → σ
  digit : BatchReq N → Use → ℕ → σ
attribute [local instance] Plan.same Plan.one

namespace Plan
variable {N : ℕ} (p : Plan N)
/-- The public values are the request and the openings so far. -/
abbrev View (N : ℕ) := BatchReq N × Opened
abbrev Bits := Row (View N) (In p.n p.ι)
abbrev Sum := Wire (View N) (In p.n p.ι)
/-- The slot of the bits of a line. -/
def home (c : Stock) (l : ℕ) : p.σ := p.group c (p.spot c l / p.M)
/-- The next four definitions are `lineAt`, `digitAt` (as a joint number), `Fills` and `Gives` of `Statement.Values`, with drops by stock. -/
def lineOf (v : View N) (P : Part) (i t : ℕ) : Option ℕ := if i < made v.1 P ∧ t < P.width * P.height then
  stocked (coefficients v.1) (fun x => p.part x.1 x.2.1) (p.home .nonce) (p.lines v.1) (v.2.top · ≠ 0) (P, i, t) else none
def digitOf (v : View N) (u : Use) (i j : ℕ) : Option ℕ := if i < made v.1 u.1 ∧ j < (p.lay u.1).slots then
  stocked (seats v.1 fun P => (p.lay P).slots) (fun x => (p.part x.1.1 x.2.1, p.test v.1 x.1.1 x.2.1 x.2.2))
    (fun m => (p.home (.digit (p.joint m).1) (p.joint m).2, p.digit v.1 (p.joint m).1 (p.joint m).2)) (6 * (allUses.map (p.digits v.1)).sum)
    (fun m => (p.joint m).2 < p.digits v.1 (p.joint m).1 ∧ v.2.digit (p.joint m).1 (p.joint m).2 ≠ none) (u, i, j) else none
abbrev Fills (v : View N) (P : Part) (i : ℕ) : Prop := i < made v.1 P ∧
  (∀ s, ∀ j < (p.lay P).slots, p.digitOf v (P, s) i j ≠ none) ∧ (P ≠ .low → ∀ t < P.width * P.height, p.lineOf v P i t ≠ none)
abbrev Gives (v : View N) (P : Part) (i : ℕ) : Prop := p.Fills v P i ∧ (P = .low →
  ((v.1.attempts.getD i default).1.1 = 0 → p.Fills v .kept (v.1.attempts.getD i default).1.2) ∧
  ((v.1.attempts.getD i default).2.1 = 0 → p.Fills v .fresh (v.1.attempts.getD i default).2.2))
/-- The entered bits of column `d` in group `g` of a stock. -/
def column (c : Stock) (g : ℕ) (d : p.ι) : p.Bits := fun i =>
  if h : g < p.n ∧ i < 23 then .input (p.T.enter c.family) ((c, ⟨g, h.1⟩, d), ⟨i, h.2⟩) else 0
/-- The lines of a stock and the parts of a kind in slot `s`. -/
def mine (s : p.σ) (c : Stock) : List ℕ := (List.range (p.most c)).filter (p.home c · = s)
def parts (s : p.σ) (P : Part) : List ℕ := (List.range (p.most (.mask P) / (p.lay P).slots)).filter (p.part P · = s)
/-- The digits of all lines of the slot. -/
def lined (s : p.σ) : Build (View N) (In p.n p.ι) (Stock → ℕ → p.Bits) := do
  let a ← each (fun c => each (fun g => chains ((List.range p.M).map p.chain) c.width (p.column c g))
    ((p.mine s c).map (p.spot c · / p.M)).dedup) allStocks
  pure fun c l => a c (p.spot c l / p.M) (p.chain (p.spot c l))
variable (line : Stock → ℕ → p.Bits) (nonce : ℕ → p.Bits × p.Sum) (ten : Use → ℕ → p.Bits)
/-- Place `t` of part `i`. An attempt rounds its line. A part of a nonce takes the digits of the kept line that the tops name. -/
def place (P : Part) (i t : ℕ) : Build (View N) (In p.n p.ι) (Spot (View N) (In p.n p.ι)) :=
  if P = .low then do lastSteps (← firstSteps p.k (line .round (1536 * i + t))) else do
    let kept (v : View N) := p.lineOf v P i t
    let x : p.Bits := fun e => .route (p.T.top + 2) (p.most .nonce) kept fun l =>
      if p.home .nonce l = p.part P i then (nonce l).1 e else 0
    let f ← agrees x 9 10
    pure ⟨f.when (p.T.top + 2) (kept · ≠ none), fun e => if e < 9 then x e else if e = 10 then x 19 else 0, 0⟩
/-- The places and test slots of a part. -/
abbrev Made := (ℕ → Spot (View N) (In p.n p.ι)) × (ℕ → ExactSeeds.Prep.Wiring.Slot (View N) (In p.n p.ι))
def whole (P : Part) (i : ℕ) : Build (View N) (In p.n p.ι) p.Made := do
  let x ← upTo (P.width * P.height) (p.place line nonce P i)
  let s ← slots (p.lay P) (P = .low) (fun t => (x t).flag) (fun t => (x t).pay) fun j => line (.mask P) ((p.lay P).slots * i + j)
  pure (x, s)
variable (made : Part → ℕ → p.Made)
/-- The wire `g` of the digit line that test slot `l` takes for the use `u`. -/
def taken (u : Use) (l : ℕ) (g : Use × ℕ → p.Sum) : p.Sum :=
  .route p.T.high (6 * (allUses.map fun v => p.most (.digit v)).sum) (fun v => p.digitOf v u (l / (p.lay u.1).slots) (l % (p.lay u.1).slots))
    fun m => let x := p.joint m
      if x.2 < p.most (.digit x.1) ∧ p.home (.digit x.1) x.2 = p.part u.1 (l / (p.lay u.1).slots) then g x else 0
/-- The sums that open. -/
def opens : Opening p.n → p.Sum
  | .top l e => if l < p.most .nonce then .when 0 (fun v => l < p.lines v.1) (if e = 0 then (nonce l).2 else
      line .nonce l (20 + e) + (line .nonce l (19 + e)).when (p.T.top + (e - 1)) fun v => bit (v.2.top l) (e - 1) = 0) else 0
  | .high u l e => if l < p.most (.digit u) then (ten u l (6 + e)).when 0 fun v => l < p.digits v.1 u else 0
  | .mid u l e => if e < 6 - u.bits then p.taken u l fun x => ten x.1 x.2 (u.bits + e) else 0
  | .theta u l e => let J := (p.lay u.1).slots
    if l / J < p.most (.mask u.1) / J ∧ e < u.bits then p.taken u l fun x => ((made u.1 (l / J)).2 (l % J)).place (u.shift + e) + ten x.1 x.2 e else 0
/-- The wire, if part `i` gives output, and else 0. -/
def given (P : Part) (i : ℕ) (a : p.Sum) : p.Sum :=
  if i < p.most (.mask P) / (p.lay P).slots then a.when (max (p.T.top + 2) p.T.high) fun v => p.Gives v P i else 0
/-- The outputs in bits. -/
def gives : Out p.n → p.Sum
  | .w1 l e => p.given .low (l / 1536) (((made .low (l / 1536)).1 (l % 1536)).w1 e)
  | .table P l high k => let J := (p.lay P).slots; let x := (made P (l / J)).2 (l % J)
    p.given P (l / J) (if high then x.high k else below 32 x.low k)
  | .lam P l => let J := (p.lay P).slots; p.given P (l / J) ((made P (l / J)).2 (l % J)).lam
  | _ => 0
/-- **The program of slot `s` in a batch.** -/
def batch (s : p.σ) : Build (View N) (In p.n p.ι) ((Opening p.n → p.Sum) × (Out p.n → p.Sum)) := do
  let line ← p.lined s
  let nonce ← each (fun l => foldLarge (line .nonce l)) (p.mine s .nonce)
  let ten ← each (fun u => each (fun l => foldSmall (line (.digit u) l)) (p.mine s (.digit u))) allUses
  let made ← each (fun P => each (p.whole line nonce P) (p.parts s P)) allParts
  pure (p.opens line nonce ten made, p.gives made)
/-- Its sums and its gates. -/
@[irreducible] def run (s : p.σ) := p.batch s 0
/-- A node is a gate of a slot. -/
abbrev Nodes := (s : p.σ) × Node (p.run s).2 p.T.depth
/-- A wire of slot `s`, as a sum on the entered bits and nodes of this slot. -/
def lin (r : BatchReq N) (s : p.σ) (w : p.Sum) : Lin (In p.n p.ι ⊕ p.Nodes) :=
  ⟨fun o y => if y.elim (fun a => p.group a.1.1 a.1.2.1) (·.1) = s then ((w.terms (r, o)).count (y.map id (·.2.1.1)) : ℕ) else 0,
    fun o => w.const (r, o)⟩
/-- The slot that computes an opening, and an output. -/
def opening : Opening p.n → p.σ
  | .top l _ => p.home .nonce l
  | .high u l _ => p.home (.digit u) l
  | .mid u l _ | .theta u l _ => p.part u.1 (l / (p.lay u.1).slots)
def output : Out p.n → p.σ
  | .w1 l _ => p.part .low (l / 1536)
  | .table P l .. | .lam P l => p.part P (l / (p.lay P).slots)
  | _ => p.first
end Plan

noncomputable section
namespace Design
open Classical
open ExactSeeds.Prep.Sizes (schedule)
variable {N : ℕ} (D : Design N) (Λ : D.Pattern) (b : Stock → ℕ) (r₀ : BatchReq N)
/-- The plan of a design and its rule. Positions of lines and the slots of groups and parts are read at the request `r₀`. -/
@[reducible] def plan : Plan N := ⟨D.M, D.k, D.n, D.ι, D.base.σ, fun l => D.chain l, schedule D.k D.sortRounds, D.lay, D.lines, D.digits, b,
  fun c => D.spot r₀ c, joint, D.base.base, Λ.group r₀, Λ.part r₀, Λ.test, Λ.digit⟩
/-- The design with the written program for `b s` lines in stock `s`. -/
@[reducible] def written : Design N :=
  { D with
    times := (D.plan Λ b r₀).T, Node := (D.plan Λ b r₀).Nodes, nodes := inferInstance, keeps := fun _ _ => True
    round := fun x => ((D.plan Λ b r₀).run x.1).2[x.2.1].round
    prods := fun r x => ((D.plan Λ b r₀).run x.1).2[x.2.1].prods.map fun t => ((D.plan Λ b r₀).lin r x.1 t.1, (D.plan Λ b r₀).lin r x.1 t.2)
    lin := fun r x => (D.plan Λ b r₀).lin r x.1 ((D.plan Λ b r₀).run x.1).2[x.2.1].lin
    opens := fun r y => let s := (D.plan Λ b r₀).opening y; (D.plan Λ b r₀).lin r s (((D.plan Λ b r₀).run s).1.1 y)
    gives := fun r y => let s := (D.plan Λ b r₀).output y; (D.plan Λ b r₀).lin r s (((D.plan Λ b r₀).run s).1.2 y) }
/-- Each request that fits has at most `b s` lines in stock `s`, and the lines of the rounding serve all attempts that are built. -/
def Whole : Prop := D.Within b ∧ 1536 * (b (.mask .low) / (D.lay .low).slots) ≤ b .round
/-- On all public values, each factor and each linear part of a node has at most `B` terms, and each sum of bits that opens or goes out `B'`. -/
def Sparse (B B' : ℕ) : Prop := let reads (x : Lin (In D.n D.ι ⊕ D.Node)) (o : Opened) := #{y | x.coef o y ≠ 0}
  ∀ r o, (∀ x, reads (D.lin r x) o ≤ B ∧ ∀ t ∈ D.prods r x, reads t.1 o ≤ B ∧ reads t.2 o ≤ B) ∧
    (∀ y, reads (D.opens r y) o ≤ B') ∧ ∀ y, reads (D.gives r y) o ≤ B'
/-- The bounds on terms, for digits of lines with at most `L` terms. -/
def Thin (L B B' : ℕ) : Prop := (∀ i, terms (D.chain i) ≤ L) ∧ 4 * L + 11 ≤ B ∧ 72 ≤ B ∧ ∀ P, let T := D.lay P
  19 * T.block ≤ B ∧ 3 * spread T + 13 ≤ B ∧ (2 * T.size + 24) * spread T + 3 * L + 106 ≤ B'

/-- **The written program computes the forms and keeps to the rule,** for each setting, code within the bounds on `Q`, sorting, count of lines that is `Whole`
and rule with drops by stock that is the same for all requests, in the rounds and within the size of `Sized`, and within each pair of bounds that meets `Thin`. The
size holds for the whole list of gates of a slot too. -/
def Written : Prop := ∀ (N : ℕ) (D : Design N) (Λ : D.Pattern) (b : Stock → ℕ) (r₀ : BatchReq N) (L B B' : ℕ), D.Narrow → D.Whole b → Λ.Drops →
  Λ.Steady → D.Thin L B B' →
  let W := D.written Λ b r₀
  (W.times.Ok ∧ W.times.tied + 4 ≤ W.times.depth ∧ ∀ x, 1 ≤ W.round x ∧ W.round x ≤ W.times.depth) ∧ W.Computes ∧
    Pattern.Keeps (D := W) ⟨Λ.part, Λ.test, Λ.group, Λ.digit, Λ.top, Λ.spread⟩ (fun _ x => x.1) ∧ W.Sparse B B' ∧
    ∀ s, (#{x : W.Node | x.1 = s} ≤ (Λ.size b r₀ s).1 ∧ ∀ r, ∑ x : W.Node with x.1 = s, (W.prods r x).length ≤ (Λ.size b r₀ s).2) ∧
      ((D.plan Λ b r₀).run s).2.length ≤ (Λ.size b r₀ s).1 ∧ (((D.plan Λ b r₀).run s).2.map (·.prods.length)).sum ≤ (Λ.size b r₀ s).2
end Design
end
end ExactSeeds.SlotBatch.Prep
