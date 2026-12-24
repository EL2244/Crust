import Aggregate.Inner.Statement.GameBase
import Aggregate.Unregistered.Statement.Games.Fold
import Aggregate.Unregistered.Statement.Games.Walk
import Aggregate.Unregistered.Statement.Inner.Pinned
/-! # The inner proof for unregistered keys as a hashed protocol

This module writes the inner verifier of section 5 of specs/unregistered-keys.md as it runs: `innerQ`
commits Merkle trees and opens rows of them. Trees 0 to 3 are the pair table and the oracles O1, O2 and O3, and the
levels of the opening follow. The module counts the rounds and fixes the shapes of the trees. It then places the inner
proofs in the extraction game `innerGame`. The statements compare `innerQ` with the verifier that takes each oracle
whole, and they bound the chance that extraction fails. -/
open Aggregate.Iop.Fields Aggregate.Iop.Inner.Any Aggregate.Iop.Inner.Open

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

variable {Row S : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

/-- Word `w` of half `π` in a row `r` of the pair table, at two values a word. Half 0 has 132 + `np n` values and starts
at word 0, and half 1 has 128 + `np n` values and starts at word (132 + `np n`) / 2. Words past the end of the half
are zero. -/
noncomputable def half (n : ℕ) (π : Fin 2) (r : Row) (w : ℕ) : K :=
  if 2 * w < (if π = 0 then 132 else 128) + np n then
    wd r ((if π = 0 then 0 else (132 + np n) / 2) + w) else 0

/-- The rows `c₀` are the pair table of the matrices in `Z`. At each position `x`, every word of each half of the row with
the index of `x` equals the word that `leafItem` computes. -/
def IsC0 (Z : Digested) (c₀ : ℕ → Row) : Prop :=
  ∀ x ∈ positions, ∀ π w, half wd Z.pins.n π (c₀ (index Z.pins.capLog x)) w =
    leafItem β Z.l Z.pins.n π x w

/-- The opening of section 9 of specs/aggregate-inner-proof.md, run on rows of committed trees, with output `out`. Group
0 is tree 1 (O1) with the one claim `c`. Group 1 batches the seven claims `cs` by powers of one challenge, and it
reads the columns `ids₂` from tree 2 (O2) and the columns `ids₃` from tree 3 (O3). -/
noncomputable def openingQ (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4)
    (cs : Fin 7 → Claim E4) (out : S) : Iop Row S :=
  .after (send (Fin 64 → E4) fun sl₀ => check (∑ b : Fin 64, eqv 6 c.pbit b * sl₀ b = c.val) <|
    switchQ P.c₀ P.g₀.kappa P.ids₀ 1 1 (fun r _ => column wd P.ids₀ r) c.prow c.pcol sl₀) fun R =>
  .after (Open.rounds 0 (6 + P.g₁.kappa + P.g₁.logMsg) (∑ t : Fin 7, R.2 ^ (t : ℕ) * (cs t).val) 0 0
    fun h pt _ => send (Fin 64 → E4) fun sl₁ =>
    check (h = (∑ t : Fin 7, R.2 ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow (drop (6 + P.g₁.kappa) pt) *
      Open.ext P.g₁.kappa (cs t).wcol (drop 6 pt) * Open.ext 6 (cs t).wbit pt) *
        ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
    switchQ P.c₁ P.g₁.kappa P.ids₁ 2 3
      (fun r₂ r₃ col => if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col)
      (drop (6 + P.g₁.kappa) pt) (drop 6 pt) sl₁) fun G =>
  boundariesQ wd e4 P.pow out 0 P.levels R.1 (some G.1) G.2

/-- The inner verifier on the statement `Z`, with trees 0 and 1 already committed. It samples O1, runs the ring check, in
which it commits O2 and opens `t` rows of the pair table, commits O3, and runs the arithmetic table with the link, the
Boolean half and the opening, and it outputs the claims that leave. The opened rows give the `t` items numbered 5 `n`
+ 271 to 5 `n` + 270 + `t`, each half taking its own words, and `packB` gives all other items. -/
noncomputable def innerQ (Z : Digested) : Iop Row (List (Leaving E4)) :=
  let n := Z.pins.n
  let t := Z.pins.t
  .after (draw (Fin (n + 17) → E4) fun p₁ => send E4 fun v₁ =>
    Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) fun a =>
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg ((Query t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  let qs := queryList t Z.pins.capLog d.1
  .read 0 t (fun q => index Z.pins.capLog (qs.getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (n + 6) 0).bind fun s => send (Read K 2 2) fun fu =>
    ret fun π i => if h : 5 * n + 271 ≤ i ∧ i - (5 * n + 271) < t then half wd n π (rows ⟨_, h.2⟩)
      else packB β Z.l n t a.2.2 d.2 qs s fu π i) fun items =>
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m =>
    (Z.parts.boolean (Z.parts.links m) a.1 a.2.1).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.seven s₂ s₃ o.1) (o.2.2.1 :: o.2.2.2 :: List.ofFn o.1.wires)

/-- The number of rounds of the arithmetic table and the link after the sample of O3: one round for the other draws of R0,
then R1, the link, and R2 to R6. The term 30 counts the round of step 4 of the link and the 29 rounds of step 5. R7
does not run in this form. -/
noncomputable def machineRounds (M : Rm K) : ℕ :=
  1 + (M.lr + 1) +
    (1 + denseRounds 6 (Trees.layers 5) 8 + 30 + denseRounds 10 (Trees.layers (M.n + 1)) 7 +
      botRounds 10 (M.n + 4) + (M.n + 5)) +
    (denseRounds (M.lmc + 1) (Trees.layers 5) 0 + M.lc + 1) + (7 * (M.lc + 1) + 31 + (M.l3 + 2)) +
    (M.lv1 + 2) + (denseRounds M.lm (Trees.layers 7) (M.cut + 1) + botRounds M.lm (M.cut + 4) + 1)

/-- The round in which step l = 0 of the opening's loop over levels starts. Before it come 2 n + 12 rounds for the sample
of O1 and the ring check, the sample of O3, `machineRounds`, and n + 64 rounds for the Boolean half. The last three
terms count the ring switch and column rounds of group 0, the batching rounds of group 1, and its ring switch and
column rounds. -/
noncomputable def firstBoundary (Z : Digested) : ℕ :=
  2 * Z.pins.n + 12 + 1 + machineRounds Z.M + (Z.pins.n + 64) +
    (1 + Z.pins.g₀.kappa) + (6 + Z.pins.g₁.kappa + Z.pins.g₁.logMsg) + (1 + Z.pins.g₁.kappa)

/-- The round in which step `l` of the opening's loop over levels starts. Each earlier level adds one round for zd, one
for its queries, and one for each fold. -/
noncomputable def boundaryAt (Z : Digested) (l : ℕ) : ℕ :=
  firstBoundary Z + ((Z.pins.levels.take l).map fun lv => 2 + lv.fold).sum

/-- The number of rounds of an inner proof. The last step of the opening adds one round for its queries and one round for
each of its `tot` variables. -/
noncomputable def innerRounds (Z : Digested) : ℕ :=
  boundaryAt Z Z.pins.levels.length + 1 + (Z.pins.bounds.getLast?.map Boundary.tot).getD 0

variable {T : Sorts} {U Y : Type}

/-- The shapes of the trees of an inner proof. The pair table has 2^22 rows of 130 + `np` words, a cap of 2^`capLog`
digests in round 0, and steps of four digests, with one step of two if 22 - `capLog` is odd. O1, O2 and O3 are
committed in rounds 0, n + 4 and 2 n + 12, and level l in round `boundaryAt Z l` with rows of 4 * 2^`fold` words. -/
noncomputable def trees (b : Labels T) (Z : Digested) : List (Shape T) :=
  let P := Z.pins
  let top := 22 - P.capLog
  [⟨0, 0, P.capLog, List.replicate (top % 2) 1 ++ List.replicate (top / 2) 2, b.regLeaf P.n,
      b.regNode P.n, 130 + np P.n⟩,
    proofTree b 0 (2 ^ P.capLog) P.c₀ Z.ids₁.card, proofTree b (P.n + 4) 0 P.c₁ Z.M.ids₂.card,
    proofTree b (2 * P.n + 12) 0 P.c₁ Z.M.ids₃.card] ++
  (P.levels.zip (P.bounds.filterMap Boundary.next)).zipIdx.map fun x =>
    proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold)

/-- The shapes of the arithmetic table in the three size classes. Each tuple is (nu, lr, le, lc, len(MC), lm), as in the
table of section 5 of specs/unregistered-keys.md. -/
def shapes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(6, 13, 13, 13, 11, 10), (8, 14, 14, 14, 11, 10), (10, 15, 15, 15, 12, 10)]

/-- The statement `Z` meets `Z.Fits`, and its arithmetic table has one of the three `shapes`. -/
def Pinned (Z : Digested) : Prop :=
  Z.Fits ∧ (Z.M.n, Z.M.lr, Z.M.le, Z.M.lc, Z.M.lmc, Z.M.lm) ∈ shapes

/-- What the start of an inner transcript fixes, apart from the caps and the digest of the list. `pins` holds the
parameters of the size class, and `M` holds the shape and tables of the arithmetic table with the count s of used
slots. `ids₁` is the set of sent columns of O1, and `clear` holds the digest words. -/
structure Head where
  pins : Inner.Pins
  M : Rm K
  ids₁ : Finset ℕ
  clear : ℕ → ℕ → BitVec 64

/-- The inner statement that joins the head `h` with the list `L` of records and the matrices of the slots. The matrices
are the ring elements `a` and `b` of the pair table. -/
def Head.on (h : Head) (L : List Pair) (a b : ℕ → ℕ → ℤ) : Digested := ⟨h.pins, h.M, h.ids₁, ⟨a, b, L, h.clear⟩⟩

/-- The inner statement with s - 16 empty records and zero matrices. It serves the definitions that read only the length
of the list. -/
def Head.blank (h : Head) : Digested := h.on (List.replicate (h.M.s - 16) ([], [])) 0 0

/-- How the game reads the hash inputs of an inner proof. `head` parses the start of a transcript or gives none, `dg` is
the digest of its list, `labels` names the hash labels of the trees, and `q` is the verifier in flat form for a start
and a list. `items` reads the items of a message, `stream` turns a hash value into the draws of a round, `caps` reads
the cap digests in the message of a round, `e4` makes an element from four words, and `fill` is a default row. -/
structure Reader (T : Sorts) (U Y : Type) where
  head : Start T → Option Head
  dg : Start T → T.Dig
  labels : Labels T
  q : Start T → List (Entry T) → FlatQ U Y T.Ws (List (Leaving E4))
  items : T.Msg → ℕ → U
  stream : T.Val → Y
  caps : Start T → ℕ → T.Msg → List T.Dig
  e4 : (Fin 4 → K) → E4
  fill : T.Ws

variable (L : Reader T U Y) (F : FoldGame.Any.Reader T E4)

/-- Word `i` of the hash input `ws`, read as an element of `K`. It is zero past the end of the input. -/
noncomputable def wordOfCell (ws : T.Ws) (i : ℕ) : K := word ((F.words ws).getD i 0).toNat

/-- The inner proofs as the game sees them: a start counts if `L.head` parses it, its list has s - 16 records in a room of
2^n - 16, an output is good if all its claims hold, and a digest has 7 words. For all matrices whose pair table is the
rows `c₀`, `found` asks for a good table among the candidates decoded from the rows `c₁` of O1, and `holds` asks for
some good table on the columns `ids₁`. The fields `q`, `found` and `holds` inside `frame` are placeholders. -/
noncomputable def reading : WalkGame.Any.Reading T U Y (List (Leaving E4)) where
  frame :=
    { admits := fun st => L.head st ≠ none
      weight := fun st => (L.head st).elim 0 fun h => h.M.s - 16
      room := fun st => (L.head st).elim 0 fun h => 2 ^ h.pins.n - 16
      rounds := fun st => (L.head st).elim 0 fun h => innerRounds h.blank
      dg := L.dg
      trees := fun st => (L.head st).elim [] fun h => trees L.labels h.blank
      q := fun _ _ => .done none
      items := L.items
      stream := L.stream
      caps := L.caps
      good := fun st out => ∀ h ∈ L.head st, ∀ c ∈ out, c.Holds h.blank.data
      derived := fun st c₀ => ∀ h ∈ L.head st, ∃ a b, IsC0 (wordOfCell F) (h.on [] a b) c₀
      found := fun _ _ _ _ => False
      holds := fun _ _ _ => False
      fill := L.fill
      hw := 7 }
  q := L.q
  found st c₀ c₁ ρ := ∀ h ∈ L.head st, ∀ a b, let Z := h.on (F.pairs ρ) a b
    IsC0 (wordOfCell F) Z c₀ →
      ∃ t ∈ Z.list fun x => column (wordOfCell F) h.ids₁ (c₁ x), Z.l.Good (Z.slotsOf t)
  holds st c₀ ρ := ∀ h ∈ L.head st, ∀ a b, let Z := h.on (F.pairs ρ) a b
    IsC0 (wordOfCell F) Z c₀ → ∃ t, On h.pins.g₀ h.ids₁ t ∧ Z.l.Good (Z.slotsOf t)

/-- The game that `reading` builds on `G`, with the bound `caps.κ` on the error of a round. -/
noncomputable def innerGame (G : GameK T) : GameK T := (reading L F).game caps.κ G

/-- The labels of keys and of message lists differ, and no label of a tree equals either of them. The tag of each parsed
start differs from the tag of the fold. On each list `ρ`, the flat verifier `L.q` is fair and runs `innerQ` on the
records of `ρ` with zero matrices. -/
def Reader.Reads [Inhabited T.Ws] [Fintype Y] [Nonempty Y] (G : GameK T) : Prop :=
  G.keyLab ≠ G.frame.msgLab ∧
  (∀ n, ∀ lab ∈ [L.labels.regLeaf n, L.labels.regNode n, L.labels.leaf, L.labels.node],
    lab ≠ G.frame.msgLab ∧ lab ≠ G.keyLab) ∧
  ∀ st, ∀ h ∈ L.head st, st.tag ≠ F.tag ∧
    ∀ ρ, (L.q st ρ).Fair ∧ (L.q st ρ).iop = innerQ (wordOfCell F) L.e4 (h.on (F.pairs ρ) 0 0)

/-- For each parsed start, the blank statement of its head is `Pinned`. Its tables also meet `h.M.Means` at the number of
queries `h.pins.t`. -/
def Reader.Classes : Prop := ∀ st, ∀ h ∈ L.head st, Pinned h.blank ∧ h.M.Means h.pins.t

/-- Each parsed start has the parameters and tables of one size class in `pinnedClasses`, and the columns `cols₁` of O1.
Its count s of used slots meets 16 < s <= 2^n, as the native verifier requires. -/
def Reader.AtPins : Prop :=
  ∀ st, ∀ h ∈ L.head st, ∃ c ∈ pinnedClasses, ∃ s, 16 < s ∧ s ≤ 2 ^ c.1.n ∧
    h.pins = c.1 ∧ h.M = c.2.rm β s ∧ h.ids₁ = cols₁

/-- Let the statement on the list `ρ` and the matrices `a`, `b` be `Pinned`, and let the rows `ws 0` be their pair table.
Let `p` be the verifier's tree that takes O1 whole from the rows `ws 1`, and let `p'` be the tree of `innerQ` on the
rows `ws`, with zero matrices in its statement. If `p` is `Doomed` for `κ` and `good`, then so is `p'`. The converse
holds if any 128 words are the first words of some row and `e4` is onto. -/
def InnerTreeStmt : Prop :=
  ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (h : Head)
    (ρ : List Pair) (a b : ℕ → ℕ → ℤ) (ws : ℕ → ℕ → Row) (κ : ENNReal)
    (good : List (Leaving E4) → Prop), Pinned (h.on ρ a b) → IsC0 wd (h.on ρ a b) (ws 0) →
    let p := (h.on ρ a b).parts.tree fun x => column wd h.ids₁ (ws 1 x)
    let p' := (innerQ wd e4 (h.on ρ 0 0)).tree ws
    (Doomed κ good p → Doomed κ good p') ∧
    ((∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) → Function.Surjective e4 →
      Doomed κ good p' → Doomed κ good p)

/-- Let the blank statement of `h` be `Pinned`. On any list and matrices, `innerQ` commits its trees in order from tree 2
on and in the rounds that `trees` names, each run that it does not refuse has `innerRounds` rounds, and a fair flat
form exists with 118 drawn words a round. At nu = 6, 8 and 10 there are 779, 839 and 905 rounds, 145, 145 and 161
digests in message 0 (the cap entries plus one), and 9523984, 17650448 and 60117792 places in the trees, and each
later message has at most 128 cap entries. The number 60117792 is at least 2^25.835 and below 2^25.845. The values
905, 60117792 and 160 are at most `caps.R`, `caps.n0` and `caps.β`. -/
def InnerShapeStmt : Prop :=
  (∀ (T : Sorts) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)
    (lb : Labels T) (h : Head) (ρ : List Pair) (a b : ℕ → ℕ → ℤ), Pinned h.blank →
    let q := innerQ wd e4 (h.on ρ a b)
    q.Ordered 2 ∧ Timed (trees lb h.blank) q 0 ∧ (∀ ws, Rounds (q.tree ws) (innerRounds h.blank)) ∧
    (∀ (U : Type), ∃ p : FlatQ U (Fin 118 → Word) Row _, p.Fair ∧ p.iop = q) ∧
    (h.pins.n, innerRounds h.blank, entries (trees lb h.blank) 0 + 1,
      ((trees lb h.blank).map fun t => places t.capLog t.steps).sum) ∈
      [(6, 779, 145, 9523984), (8, 839, 145, 17650448), (10, 905, 161, 60117792)] ∧
    ∀ r ≠ 0, entries (trees lb h.blank) r ≤ 128) ∧
  2 ^ 5167 ≤ 60117792 ^ 200 ∧ 60117792 ^ 200 < 2 ^ 5169 ∧ 905 ≤ caps.R ∧ 60117792 ≤ caps.n0 ∧ 160 ≤ caps.β

/-- Assume that `L.stream` meets `Uniform` at `caps`, that `F.Coded G 1008` holds, and that `L` meets `L.Reads` and
`L.Classes`. Then `innerGame L F G` meets `RulesK` at `caps` and 1008, and it meets `Rooms` at 1008. The number 1008
is the most records in one list. -/
def InnerRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y : Type) [Inhabited T.Ws] [Fintype T.Val] [Fintype Y] [Nonempty Y]
    (L : Reader T U Y) (F : FoldGame.Any.Reader T E4) (G : GameK T), Uniform G.frame L.stream caps →
    F.Coded G 1008 → L.Reads F G → L.Classes →
    RulesK (innerGame L F G) caps 1008 ∧ Rooms (innerGame L F G) 1008

/-- The extractor succeeds on an honest O1. Let `h` be the head that `L.head` parses from the start `st`, and let `Z` join
`h` with the records of the list `ρ` and the matrices `a`, `b`. Assume that `Z` is `Pinned` and that the rows `c₀` are
its pair table. Assume that the rows `c₁` commit a table `t` on the columns `h.ids₁` whose slots are good for `Z`.
Then `found` holds for `st`, `c₀`, `c₁` and `ρ`, and it speaks of all matrices with the pair table `c₀`. -/
def InnerHonestStmt : Prop :=
  ∀ (T : Sorts) (U Y : Type) (L : Reader T U Y) (F : FoldGame.Any.Reader T E4) (st : Start T),
    ∀ h ∈ L.head st, ∀ (c₀ c₁ : ℕ → T.Ws) (ρ : List (Entry T)) (a b : ℕ → ℕ → ℤ) (t : Tab K),
    let Z := h.on (F.pairs ρ) a b
    Pinned Z → IsC0 (wordOfCell F) Z c₀ → On h.pins.g₀ h.ids₁ t →
    Commits cm h.pins.g₀ h.ids₁ t (fun x => column (wordOfCell F) h.ids₁ (c₁ x)) →
    Z.l.Good (Z.slotsOf t) → (reading L F).found st c₀ c₁ ρ

/-- A reader that meets `L.AtPins` also meets `L.Classes`. So the fixed tables of the three size classes leave no further
hypothesis on classes. -/
def InnerPinsStmt : Prop := ∀ (T : Sorts) (U Y : Type) (L : Reader T U Y), L.AtPins → L.Classes

/-- Assume that `L.stream` meets `Uniform` at `caps`, that `L` meets `L.Reads` and `L.AtPins`, and that `F.Ok G caps 1008`
holds. Then the game `g` of the inner proofs and the fold of claims together meets `RulesK` at `caps` and 1008. Take
any function `luck` of errors charged to calls that meets `Charges` for `g`, any program `P` within the caps `q`, `d`,
`n`, and any start state of mass 1. For all positive `a` and `e`, the chance of `FoldGame.Any.Miss` and the chance
that the extractor fails on the measured database are each at most the square of `yK`. If `q` = 0, the chance of
`FoldGame.Any.Miss` is at most `P.lucky ψ luck` + 161 n^2 / 2^449. -/
def InnerEndStmt : Prop :=
  ∀ (T : Sorts) (U Y Mem : Type) [Inhabited T.Ws] [Fintype (Cell T)] [Fintype T.Val] [Fintype Y]
    [Nonempty Y] [AddCommGroup T.Val] [Fintype Mem] (L : Reader T U Y) (F : FoldGame.Any.Reader T E4)
    (G : GameK T), Uniform G.frame L.stream caps → L.Reads F G → L.AtPins → F.Ok G caps 1008 →
    let g := foldGame F (innerGame L F G)
    RulesK g caps 1008 ∧ ∀ (k : ℕ) (luck : Compressed.DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem k)
      (ψ : Reg (Cell T) T.Val Mem k → ℂ) (q d n : ℕ), Circuit.Unregistered.KDefine.Charges g luck → P.Caps q d n → mass ψ = 1 →
      (∀ a e : ℝ, 0 < a → 0 < e →
        P.prob ψ (FoldGame.Any.Miss F (innerGame L F G)) ≤ yK caps 1008 q d n (P.lucky ψ luck) a e ^ 2 ∧
        Chains.measured P ψ (fun _ D => g.ExtFails D) ≤ yK caps 1008 q d n (P.lucky ψ luck) a e ^ 2) ∧
      (q = 0 → P.prob ψ (FoldGame.Any.Miss F (innerGame L F G)) ≤ P.lucky ψ luck + 161 * n ^ 2 / 2 ^ 449)

end Aggregate.Iop.InnerGame.Any
