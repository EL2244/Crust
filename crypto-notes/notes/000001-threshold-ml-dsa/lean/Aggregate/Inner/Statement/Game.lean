import Aggregate.Inner.Statement.GameBase
import Aggregate.Inner.Statement.Pinned
import Aggregate.Outer.Statement.Scheme
/-! # Inner proofs and the fold of claims in the extraction game

This module places the inner proof and the fold of claims (section 8 of specs/aggregate-proof-system.md) in the game
that bounds the extractor's failure. It restates only what reads the digest, the rows of the key table or the count of
64 spare slots, and takes everything else from the inner-proof and fold games of the ring digest. An inner proof here
uses the fixed tables of its size class, so no premise on those tables is needed. The last statements give the rules
of the combined game and the bound on the chance of a miss. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.InnerGame Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Scheme Compressed

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Oracle Aggregate.Iop.WalkGame
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt
open Aggregate.Iop.InnerGame (column index sampled openingQ Labels nums wordOfCell)
open Aggregate.Iop.FoldGame (Fold state defined named roots)

namespace Aggregate.Iop.Mod.InnerGame

open Aggregate.Iop.Fields (K E4)

section Check
variable {Row : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

/-- Word `w` of half `π` in the key-table row `r`, where `wd r i` is word `i` of `r`. A row holds half 0's 292 + np
values, then half 1's first 144 + np values, two to a word (section 3 of specs/aggregate-inner-proof.md). Words past
the end of the half are 0. -/
noncomputable def half (n : ℕ) (π : Fin 2) (r : Row) (w : ℕ) : K :=
  if 2 * w < (if π = 0 then 292 else 144) + np n then
    wd r ((if π = 0 then 0 else (292 + np n) / 2) + w) else 0

/-- The rows `c₀` are the key table of the statement `Z`. At every position `x`, the row `c₀ (index Z.pins.capLog x)` has,
in each half and word, the value that `leafItem` computes from `Z`. -/
def IsC0 (Z : Statement) (c₀ : ℕ → Row) : Prop :=
  ∀ x ∈ positions, ∀ π w, half wd Z.pins.n π (c₀ (index Z.pins.capLog x)) w =
    leafItem pinned β Z.l Z.pins.n π x w

/-- The inner verifier as an interactive protocol that commits trees and reads their rows by index. It first runs sections
4 and 5 of specs/aggregate-inner-proof.md up to the read of (fs, us), and in each half the t items from index 5 n +
278 are `half` of the t opened rows of the key table. It then commits and samples O3, runs `machine` on the items,
then `link1` and `boolean`, and ends with the opening `openingQ`. -/
noncomputable def innerQ (Z : Statement) : Iop Row (List (Leaving E4)) :=
  let n := Z.pins.n
  let t := Z.pins.t
  .after (draw (Fin (n + 13) → E4) fun p₁ => send E4 fun v₁ =>
    Z.parts.frontA.map fun t₀ => (Inner.point p₁, v₁, t₀)) fun a =>
  .commit 2 Unit fun _ => .after (sampled Z.pins.g₁ 0) fun s₂ =>
  .after (ground Z.pins.gReg ((Query t Z.pins.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) fun d =>
  let qs := queryList t Z.pins.capLog d.1
  .read 0 t (fun q => index Z.pins.capLog (qs.getD q 0)) fun rows =>
  .after ((roundsTree Z.pins.gRound 2 2 (n + 6) 0).bind fun s => send (Read K 2 2) fun fu =>
    ret fun π i => if h : 5 * n + 278 ≤ i ∧ i - (5 * n + 278) < t then half wd n π (rows ⟨_, h.2⟩)
      else packB pinned β Z.l n t a.2.2 d.2 qs s fu π i) fun items =>
  .commit 3 Unit fun _ => .after (sampled Z.pins.g₁ 1) fun s₃ =>
  .after ((Z.parts.machine items).bind fun m => Z.parts.link1.bind fun l₁ =>
    (Z.parts.boolean m.link0 l₁ a.1 a.2.1).map fun o => (m, o)) fun o =>
  openingQ wd e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ o.2.1
    (Parts.nine s₂ s₃ o.1) (o.2.2 :: List.ofFn o.1.wires)

end Check

variable {T : Sorts} {U Y : Type}

/-- The tree shapes of an inner proof for `Z`. They are the shapes `InnerGame.trees` of the ring digest's inner proof,
except that a row of the first tree, the key table's, has 218 + np words. -/
noncomputable def trees (b : Labels T) (Z : Statement) : List (WalkGame.Shape T) :=
  (Iop.InnerGame.trees b Z.old).modifyHead fun t => { t with rowLen := 218 + np Z.pins.n }

/-- What the first message of an inner proof fixes besides the key-table commitment and the message digest md. `pins` and
`tabs` are the size class and its tables, `bm` is the bitmap as a set of offsets, and `s` is the count of used slots.
`ids₁` is the set of sent columns of the slot oracle, and `words` holds the digest words. -/
structure Head where
  pins : Pins
  tabs : Tables.Tabs
  bm : Finset ℕ
  s : ℕ
  ids₁ : Finset ℕ
  words : ℕ → BitVec 64

/-- The header `h` is well formed. Its size class and tables are among the fixed classes, `s` has at most n + 1 bits, the
bitmap lies below 2^n, and the sent columns fit group 0 of the opening. -/
def Head.Ok (h : Head) : Prop :=
  (h.pins, h.tabs) ∈ pinnedClasses ∧ h.s < 2 ^ (h.pins.n + 1) ∧ h.bm ⊆ range (2 ^ h.pins.n) ∧
    h.ids₁ ⊆ range (2 ^ h.pins.g₀.kappa)

/-- The inner statement given by the first-message data `h`, the message list `ρ` and the key rows `R`. Each set offset
takes the message of its rank. Slot j takes row j of the message table of `ρ`. -/
noncomputable def Head.on (h : Head) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) : Statement :=
  pinnedInner (h.pins, h.tabs) h.ids₁ ⟨R, h.bm, Entries.gives ρ h.bm, h.words⟩ h.s (Scheme.word ρ)

/-- The table `a` serves the statement `Z`. Its slots satisfy the relation that `Good` states, and they agree with the
digest words of `Z`, as `Clear` states. -/
def Serves (Z : Statement) (a : Tab K) : Prop :=
  Good pinned Z.l (Z.old.slotsOf a) ∧ Clear pinned Z.l (Z.old.slotsOf a)

/-- How the game reads the cells of an inner proof. `head` gives the `Head` of a start if it has one, `dg` its message
digest, `labels` the labels of the trees, and `q` the flat reading of the check given the message list. `items` reads
the items of a message, `stream` the draws from a hash value, `caps` the cap digests of a message, `e4` four words as
an element of `E4`, and `fill` is a default row. -/
structure Reader (T : Sorts) (U Y : Type) where
  head : Start T → Option Head
  dg : Start T → T.Dig
  labels : Labels T
  q : Start T → List T.Txt → FlatQ U Y T.Ws (List (Leaving E4))
  items : T.Msg → ℕ → U
  stream : T.Val → Y
  caps : Start T → ℕ → T.Msg → List T.Dig
  e4 : (Fin 4 → K) → E4
  fill : T.Ws

section Leaves
variable (L : Reader T U Y) (F : FoldGame.Reader T E4)

/-- The reading of inner proofs in the game. A start is admitted if it has a `Head`, its weight is the size of the bitmap,
and it has room for 2^n - 64 messages. The extractor succeeds if, for every key table whose rows are those under the
commitment, the list decoded from the slot oracle holds a table that serves the statement. -/
noncomputable def reading : Reading T U Y (List (Leaving E4)) where
  admits st := L.head st ≠ none
  weight st := (L.head st).elim 0 fun h => #h.bm
  room st := (L.head st).elim 0 fun h => 2 ^ h.pins.n - 64
  rounds st := (L.head st).elim 0 fun h => innerRounds (h.on [] 0).old
  dg := L.dg
  trees st := (L.head st).elim [] fun h => trees L.labels (h.on [] 0)
  q := L.q
  items := L.items
  stream := L.stream
  caps := L.caps
  good st out := ∀ h ∈ L.head st, ∀ c ∈ out, c.Holds (h.on [] 0).old.data
  derived st c₀ := ∀ h ∈ L.head st, ∃ R, IsC0 (wordOfCell F) (h.on [] R) c₀
  found st c₀ c₁ ρ := ∀ h ∈ L.head st, ∀ R, let Z := h.on (ρ.map F.bytes) R
    IsC0 (wordOfCell F) Z c₀ →
      ∃ a ∈ Z.old.list fun x => column (wordOfCell F) h.ids₁ (c₁ x), Serves Z a
  holds st c₀ ρ := ∀ h ∈ L.head st, ∀ R, let Z := h.on (ρ.map F.bytes) R
    IsC0 (wordOfCell F) Z c₀ → ∃ a, On h.pins.g₀ h.ids₁ a ∧ Serves Z a
  fill := L.fill
  hw := 7

/-- The game `G` extended with inner proofs read by `reading`, at the error `nums.κ`. -/
noncomputable def innerGame (G : Game T) : Game T := (reading L F).game nums.κ G

/-- The conditions that the reader `L` must meet. No tree of the key table or of the inner proof carries the label of
message lists. A start with a header has a tag other than the fold's and a well-formed header, and for each message
list of at most 2^n - 64 messages, its cell holds the words of its code. For every message list, `L.q` is a fair
reading that equals `innerQ` on that list with no key-table entries. -/
def Reader.Ok [Inhabited T.Ws] [Fintype Y] [Nonempty Y] (G : Game T) : Prop :=
  (∀ n, L.labels.regLeaf n ≠ G.msgLab ∧ L.labels.regNode n ≠ G.msgLab) ∧
  L.labels.leaf ≠ G.msgLab ∧ L.labels.node ≠ G.msgLab ∧
  ∀ st, ∀ h ∈ L.head st, st.tag ≠ F.tag ∧ h.Ok ∧
    (∀ ρ : List T.Txt, ρ.length ≤ 2 ^ h.pins.n - 64 →
      F.words (G.code ρ) = code (ρ.map F.bytes)) ∧
    ∀ ρ, (L.q st ρ).Fair ∧
      (L.q st ρ).iop = innerQ (wordOfCell F) L.e4 (h.on (ρ.map F.bytes) 0)

end Leaves

section Fold
open Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim
variable {E : Type} [Field E] (F : FoldGame.Reader T E)

/-- The table of the fold of claims: the sum of the extension Tab of the tables and the extension Msg of the message
tables, with proof `c` taking the message list `R c`. -/
def foldTable (f : Fold T E) (R : ℕ → MsgList) : (Fin (f.MU + f.M + 6) → E) → E :=
  MessageClaim.table f.MU f.M f.ln f.k f.key fun c => Scheme.word (R c)

variable [Fintype E]

/-- After the draw `e` of the last cell, the remaining rounds of the fold of claims are doomed against `foldTable` on the
message lists that the view defines. -/
def doomedAfter (f : Fold T E) (v : View T) (e : E) : Prop :=
  let s := state F f v.chain v.vals e
  Doomed (line E 2) (ClaimFold.Holds (foldTable f (defined F v)))
    (ClaimFold.rounds f.S s.γ f.P s.todo s.Q s.claim)

/-- The game `FoldGame.foldGame` on `G` with `foldTable` as its table, where inner-proof starts keep the values of `G` in
the six fields set here and a fold start has room for 2^ln - 64 messages. For a fold, `before` bounds by
`ClaimFold.line E (roots f v.chain)` the chance that a uniform draw escapes `doomedAfter`, `after` is `doomedAfter` at
the draw made, and `ext` and `holds` say that all input claims hold on the table of the message lists `defined F v`
and `named F l` respectively. An admitted fold is accepted if no round is left and some value, times the weight at the
final point, equals the claim and holds there on the table of the named message lists. -/
noncomputable def foldGame (G : Game T) : Game T :=
  { FoldGame.foldGame F G with
    room := fun st => if G.inner st then G.room st else (F.fold st).elim 0 fun f => 2 ^ f.ln - 64
    before := fun v => if G.inner v.chain.start then G.before v else ∃ f ∈ F.fold v.chain.start,
      Pr (PMF.uniformOfFintype E) {e | ¬ doomedAfter F f v e} ≤ line E (roots f v.chain)
    after := fun v u => if G.inner v.chain.start then G.after v u else
      ∃ f ∈ F.fold v.chain.start, doomedAfter F f v (F.draw u)
    ext := fun v => if G.inner v.chain.start then G.ext v else
      ∃ f ∈ F.fold v.chain.start, ∀ j, ClaimFold.Holds (foldTable f (defined F v)) (f.P j, f.v j)
    accepts := fun r vals u => if G.inner r.chain.start then G.accepts r vals u else
      ∃ f, F.Admits r.chain.start f ∧ let s := state F f r.chain vals (F.draw u)
        s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧
          ClaimFold.Holds (foldTable f (named F r.named)) (s.Q, v)
    holds := fun st com l => if G.inner st then G.holds st com l else
      ∃ f ∈ F.fold st, ∀ j, ClaimFold.Holds (foldTable f (named F l)) (f.P j, f.v j) }

/-- The extraction misses on the database `D` if `D` holds a clash or some accepted run of `foldGame F G` is false. For an
inner proof, false means that `G.holds` fails, which for `innerGame` says that, for some key table matching its rows,
no table that meets `On` for the sent columns serves the statement. For an admitted fold, false means that some proof
c < k has `Mv` different from `MM` of its named message list, or that one of its five other claims fails on the
system's tables `entrySum`. -/
def Miss (G : Game T) (D : DB (Cell T) T.Val) : Prop :=
  G.system.ST D ∨ ∃ r, (foldGame F G).Accepted D r ∧
    if G.inner r.chain.start then ¬ G.holds r.chain.start r.com r.named else
      ∃ f, F.Admits r.chain.start f ∧ ∃ c < f.k,
        (f.inners c).Mv ≠ MM f.ln (Scheme.word (named F r.named c)) (f.inners c).zo (f.inners c).zc ∨
        ∃ i < 5, ¬ ClaimFold.Holds (entrySum f.MU f.M f.key) (claim f.MU f.M f.Cz f.ln c (f.inners c) i)

end Fold

/-- Assume a well-formed header and rows `ws 0` that are the key table of `h.on ρ R`. Then if the proof tree of the inner
proof, with slot-oracle columns read from `ws 1`, is doomed, so is the tree of `innerQ` on `h.on ρ 0`. The converse
holds when a row can carry any 128 words and `e4` is onto. -/
def TreeStmt : Prop :=
  ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (h : Head)
    (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (ws : ℕ → ℕ → Row) (κ : ENNReal)
    (good : List (Leaving E4) → Prop), h.Ok → IsC0 wd (h.on ρ R) (ws 0) →
    let p := (h.on ρ R).parts.tree fun x => column wd h.ids₁ (ws 1 x)
    let p' := (innerQ wd e4 (h.on ρ 0)).tree ws
    (Doomed κ good p → Doomed κ good p') ∧
    ((∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) → Function.Surjective e4 →
      Doomed κ good p' → Doomed κ good p)

/-- For a well-formed header, `innerQ` commits its trees in order and in the rounds of `trees`, and every run it does not
refuse has `innerRounds` rounds. A fair flat reading of it exists on a stream of 118 words. The tuple of n, the
rounds, the entries of the first message's caps, the positions and the key-table row length is one of the three
listed, and every later message has at most 128 entries. -/
def ShapeStmt : Prop :=
  ∀ (T : Sorts) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)
    (b : Labels T) (h : Head) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ), h.Ok → let Z := h.on ρ R
    (innerQ wd e4 Z).Ordered 2 ∧ Timed (trees b Z) (innerQ wd e4 Z) 0 ∧
    (∀ ws, Rounds ((innerQ wd e4 Z).tree ws) (innerRounds Z.old)) ∧
    (∀ (U : Type), ∃ q : FlatQ U (Fin 118 → Word) Row _, q.Fair ∧ q.iop = innerQ wd e4 Z) ∧
    (h.pins.n, innerRounds Z.old, entries (trees b Z) 0,
      ((trees b Z).map fun t => places t.capLog t.steps).sum,
      (trees b Z).head?.map WalkGame.Shape.rowLen) ∈
      [(8, 766, 144, 8475408, some 262), (10, 834, 160, 13456160, some 294),
        (12, 911, 160, 41243424, some 358)] ∧
    ∀ r ≠ 0, entries (trees b Z) r ≤ 128

/-- Assume the drawn values are uniform, messages are read injectively into at most 207 bytes, and the reader meets
`Reader.Ok`. Then `innerGame` meets `Rules` at `nums`. -/
def InnerRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y : Type) [Inhabited T.Ws] [Fintype T.Val] [Fintype Y] [Nonempty Y]
    (L : Reader T U Y) (F : FoldGame.Reader T E4) (G : Game T), Uniform G L.stream nums →
    (Function.Injective F.bytes ∧ ∀ t, (F.bytes t).length ≤ 207) → L.Ok F G →
    Rules (innerGame L F G) nums

/-- Assume uniform drawn values, a reader that meets `Reader.Ok`, and a fold reader that passes its tests. Then the game
with inner proofs and the fold meets `Rules`. Take a program within its call limits `q`, `d`, `n`, a charge `luck` of
errors to calls that meets `Charges`, and an initial state of mass 1. Then for all positive `a` and `e`, the chance of
`Miss` is at most the square of `yBound`. With no quantum call it is at most the charged error plus 161 n^2 / 2^449. -/
def EndStmt : Prop :=
  ∀ (T : Sorts) (U Y Mem : Type) [Inhabited T.Ws] [Fintype (Cell T)] [Fintype T.Val] [Fintype Y]
    [Nonempty Y] [AddCommGroup T.Val] [Fintype Mem] (L : Reader T U Y) (F : FoldGame.Reader T E4)
    (G : Game T), Uniform G L.stream nums → L.Ok F G → F.Ok G nums →
    let g := foldGame F (innerGame L F G)
    Rules g nums ∧ ∀ (k : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ) (P : Prog (Cell T) T.Val Mem k)
      (ψ : Reg (Cell T) T.Val Mem k → ℂ) (q d n : ℕ), Charges g luck → P.Caps q d n → mass ψ = 1 →
      (∀ a e : ℝ, 0 < a → 0 < e → P.prob ψ (Miss F (innerGame L F G)) ≤
        yBound nums q d n (P.lucky ψ luck) a e ^ 2) ∧
      (q = 0 → P.prob ψ (Miss F (innerGame L F G)) ≤ P.lucky ψ luck + 161 * n ^ 2 / 2 ^ 449)

end Aggregate.Iop.Mod.InnerGame
