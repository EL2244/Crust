import Aggregate.Outer.Statement.MessageClaim
import Aggregate.Outer.Statement.Oracle
/-! # The fold of claims as a game

This module reads the fold of claims of section 8 of specs/aggregate-proof-system.md as a game. A first hash input of
a transcript that the given game marks as an inner proof keeps that game's fields, and any other first input is parsed
as a fold of the 6 k claims of its inner proofs. The fold's doom, extraction and acceptance are judged on Tab + Msg,
the extension Tab of the tables plus the extension Msg of the message tables of the message lists that its digests
define or that the challenger names. The module ends with `FoldPinsStmt`, which states that the fixed numbers serve
every pinned layout. -/
open Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.FoldGame

variable {T : Sorts} {E : Type} [Field E]

/-- A pinned system: `name` is the system's key, and `MU`, `M`, `Cz`, `ln`, `k`, `mu`, `sl`, `cut` are its layout and its
count `k` of inner proofs. `key` lists the entries of the extension Tab of the tables. `S` holds the coordinates whose
factors of eq the last check of the fold takes. -/
structure Pinned (T : Sorts) (E : Type) where
  name : T.Dig
  (MU M Cz ln k mu sl cut : ℕ)
  key : List (Entry E)
  S : Finset (Fin (MU + M + 6))

/-- The tests on a pinned system: `k` is 1 or 4, `ln + 2 <= Cz <= MU`, `18 <= M`, and the entries pass `KeyOk`. Every
coordinate with no fixed constant under `zOf` lies in `S`, and 2^ln - 16 < 2^16. -/
def Pinned.Ok (s : Pinned T E) : Prop :=
  s.k ∈ [1, 4] ∧ s.ln + 2 ≤ s.Cz ∧ s.Cz ≤ s.MU ∧ 18 ≤ s.M ∧
    KeyOk s.MU s.ln s.mu s.sl s.cut s.key ∧ (∀ x, zOf s.MU s.M s.Cz x = none → x ∈ s.S) ∧
    2 ^ s.ln - 16 < 2 ^ 16

/-- The first message of a fold, as the fold absorbs it. `J` is the count of claims, `name` the system's key and `dgs` the
message digests. `leaves c` is the data of inner proof `c` from which its claims are read. -/
structure Opening (T : Sorts) (E : Type) where
  J : ℕ
  name : T.Dig
  dgs : List T.Dig
  leaves : ℕ → InnerClaims E

/-- A fold: a pinned system together with the message digests `dgs` and the data `inners` of the inner proofs of one first
message. -/
structure Fold (T : Sorts) (E : Type) extends Pinned T E where
  dgs : List T.Dig
  inners : ℕ → InnerClaims E

/-- The point of claim `j`, which is claim `j % 6` of inner proof `j / 6`. -/
def Fold.P (f : Fold T E) (j : Fin (6 * f.k)) : Fin (f.MU + f.M + 6) → E :=
  (claim f.MU f.M f.Cz f.ln (j / 6) (f.inners (j / 6)) (j % 6)).1

/-- The value of claim `j`, which is claim `j % 6` of inner proof `j / 6`. -/
def Fold.v (f : Fold T E) (j : Fin (6 * f.k)) : E :=
  (claim f.MU f.M f.Cz f.ln (j / 6) (f.inners (j / 6)) (j % 6)).2

/-- The fold's table Tab + Msg as a function of points, where the message table of inner proof `c` holds the words of the
message list `R c`. -/
def Fold.g (f : Fold T E) (R : ℕ → MsgList) : (Fin (f.MU + f.M + 6) → E) → E :=
  table f.MU f.M f.ln f.k f.key fun c => word (R c)

/-- How inputs and outputs of the hash are read: `tag` is the transcript tag of a fold and `systems` lists the pinned
systems. `opening` parses the message of a chain's first input as an `Opening` or fails, `pair` reads a round message
as (c0, c2), and `draw` turns a hash output into a challenge. `bytes` reads a signer's message as bytes, and `words`
reads a hashed string as a list of words. -/
structure Reader (T : Sorts) (E : Type) where
  tag : T.Tag
  systems : List (Pinned T E)
  opening : T.Msg → Option (Opening T E)
  pair : T.Msg → E × E
  draw : T.Val → E
  bytes : T.Txt → List Octet
  words : T.Ws → List W

/-- The first hash input `st` of a chain admits the fold `f` if its tag is `F.tag` and the pinned system of `f` is in
`F.systems`. Its message must parse as the first message with J = 6 k, the system's key, the digests and the inner
proofs' data of `f`. The fold must have exactly `k` digests. -/
def Reader.Admits (F : Reader T E) (st : Start T) (f : Fold T E) : Prop :=
  st.tag = F.tag ∧ f.toPinned ∈ F.systems ∧
    F.opening st.msg = some ⟨6 * f.k, f.name, f.dgs, f.inners⟩ ∧ f.dgs.length = f.k

/-- The fold that the first hash input `st` admits, chosen arbitrarily if several fit, or `none` if it admits none.
Distinct system keys make the choice unique. -/
noncomputable def Reader.fold (F : Reader T E) (st : Start T) : Option (Fold T E) :=
  if h : ∃ f, F.Admits st f then some h.choose else none

/-- The state of the fold's check: the batching challenge `γ` (gamma), the coordinates `todo` that still await a round,
the point `Q` built so far, and the running `claim`. -/
structure State (ι E : Type) where
  γ : E
  todo : List ι
  Q : ι → E
  claim : E

variable (F : Reader T E)

/-- The state after the draw `e` at the chain's last hash input, where `vals` holds the values of the earlier inputs,
newest first, and a missing value draws zero. The first input sets gamma to `e`, `todo` to `order`, `Q` to the fixed
constants with zero elsewhere, and the claim to the sum of gamma^j v_j. Each later input binds the next coordinate to
`e` and updates the claim from the (c0, c2) of its message, and it changes nothing once no coordinate is left. -/
noncomputable def state (f : Fold T E) :
    Chain T → List (Option T.Val) → E → State (Fin (f.MU + f.M + 6)) E
  | .first _, _, e =>
    ⟨e, order f.MU f.M f.Cz, fill (zOf f.MU f.M f.Cz) bit fun _ => 0, batch e f.v⟩
  | .next ch _ m, vals, e =>
    let s := state f ch vals.tail ((vals.headD none).elim 0 F.draw)
    match s.todo with
    | [] => s
    | k :: ks => ⟨s.γ, ks, Function.update s.Q k e, nextClaim s.claim (F.pair m).1 (F.pair m).2 e⟩

/-- The message list of inner proof `c` that the view defines, as bytes, or the empty list if it defines none. Outside a
clash, it defines at most one. -/
noncomputable def defined (v : View T) (c : ℕ) : MsgList :=
  if h : (v.msgLists c).Nonempty then h.some.map F.bytes else []

/-- The message list of inner proof `c` that the challenger names, as bytes, or the empty list if it names none. -/
def named (l : List (List T.Txt)) (c : ℕ) : MsgList := (l.getD c []).map F.bytes

variable [Fintype E]

/-- After the draw `e` at the chain's last hash input, the remaining rounds of the fold are doomed in the sense of
`Doomed`. Truth is judged on the table Tab + Msg of the message lists that the view defines. -/
def doomedAfter (f : Fold T E) (v : View T) (e : E) : Prop :=
  let s := state F f v.chain v.vals e
  Doomed (line E 2) (Holds (f.g (defined F v))) (rounds f.S s.γ f.P s.todo s.Q s.claim)

/-- The count of roots that a round may meet: 6 k - 1 for the draw of gamma at the chain's first hash input, and 2 for
each later round. -/
def roots (f : Fold T E) : Chain T → ℕ
  | .first _ => 6 * f.k - 1
  | .next _ _ _ => 2

/-- The game `G` with the fold of claims: a chain whose first hash input `G.inner` marks as an inner proof keeps the fields
of `G`, and any other is read as the fold that `F.fold` gives, with room for 2^ln - 16 messages, its digests as
pointers to message lists, no tree, one round for gamma and one for each free coordinate, and an error of `roots` over
the size of `E` (with no such fold, room and error are zero, and `runs`, `before`, `after`, `ext` and `holds` fail). A
view of a fold is doomed after a draw by `doomedAfter`, and before it if a uniform draw escapes `doomedAfter` with
chance at most `ClaimFold.line` of `roots`, while `ext` and `holds` ask that all 6 k claims be true on Tab + Msg of
the defined and of the named lists respectively. A run of a fold accepts if, for some admitted fold, no coordinate is
left and some value v is true at `Q` on Tab + Msg of the named lists and has v times `ClaimFold.weight` equal to the
final claim. -/
noncomputable def foldGame (G : Game T) : Game T :=
  { G with
    room := fun st => if G.inner st then G.room st else (F.fold st).elim 0 fun f => 2 ^ f.ln - 16
    msgPtrs := fun st => if G.inner st then G.msgPtrs st else (F.fold st).elim [] Fold.dgs
    shape := fun st p => if G.inner st then G.shape st p else none
    caps := fun ch => if G.inner ch.start then G.caps ch else []
    runs := fun ch => if G.inner ch.start then G.runs ch else
      ∃ f ∈ F.fold ch.start, ch.round ≤ (order f.MU f.M f.Cz).length
    line := fun ch => if G.inner ch.start then G.line ch else
      (F.fold ch.start).elim 0 fun f => (roots f ch : ℚ) / Fintype.card E
    before := fun v => if G.inner v.chain.start then G.before v else ∃ f ∈ F.fold v.chain.start,
      Pr (PMF.uniformOfFintype E) {e | ¬ doomedAfter F f v e} ≤ line E (roots f v.chain)
    after := fun v u => if G.inner v.chain.start then G.after v u else
      ∃ f ∈ F.fold v.chain.start, doomedAfter F f v (F.draw u)
    ext := fun v => if G.inner v.chain.start then G.ext v else
      ∃ f ∈ F.fold v.chain.start, ∀ j, Holds (f.g (defined F v)) (f.P j, f.v j)
    accepts := fun r vals u => if G.inner r.chain.start then G.accepts r vals u else
      ∃ f, F.Admits r.chain.start f ∧ let s := state F f r.chain vals (F.draw u)
        s.todo = [] ∧ ∃ v, v * ClaimFold.weight f.S s.γ f.P s.Q = s.claim ∧
          Holds (f.g (named F r.named)) (s.Q, v)
    holds := fun st com l => if G.inner st then G.holds st com l else
      ∃ f ∈ F.fold st, ∀ j, Holds (f.g (named F l)) (f.P j, f.v j) }

/-- What the reader must meet: `uniform` makes a draw uniform on `E`, and `bytes` makes the byte reading injective with at
most 207 bytes a message. `keys` says that two listed systems with one key are equal. `systems` says that each listed
system passes its tests, that (6 k - 1) over the size of `E` is at most the round bound `κ`, that `Cz + 24` is at most
the bound `R` on rounds, and that the hash input of a message list of at most 2^ln - 16 messages reads as its code. -/
structure Reader.Ok [Fintype T.Val] (G : Game T) (N : Nums) : Prop where
  uniform : ∀ e, chance {u | F.draw u = e} = 1 / Fintype.card E
  bytes : Function.Injective F.bytes ∧ ∀ t, (F.bytes t).length ≤ 207
  keys : ∀ s ∈ F.systems, ∀ s' ∈ F.systems, s.name = s'.name → s = s'
  systems : ∀ s ∈ F.systems, s.Ok ∧ ((6 * s.k - 1 : ℕ) : ℚ) / Fintype.card E ≤ N.κ ∧
    s.Cz + 24 ≤ N.R ∧
    ∀ ρ : List T.Txt, ρ.length ≤ 2 ^ s.ln - 16 → F.words (G.code ρ) = code (ρ.map F.bytes)

/-- The bad event on a database `D`: either `D` holds a clash (two inputs of the hash of one label with one digest), or
`foldGame F G` accepts a run `r` on a false statement. For a run of an inner proof, false means that `G.holds` fails
on the run's start, its commitment `r.com` and its named message lists. For any other run, false means that some fold
`f` admitted at the start has an inner proof `c < f.k` whose value `Mv` differs from `MM` of the named message list
`c`, or one of whose first five claims fails on the extension Tab, `entrySum f.MU f.M f.key`. -/
def Miss (G : Game T) (D : DB (Cell T) T.Val) : Prop :=
  G.system.ST D ∨ ∃ r, (foldGame F G).Accepted D r ∧
    if G.inner r.chain.start then ¬ G.holds r.chain.start r.com r.named else
      ∃ f, F.Admits r.chain.start f ∧ ∃ c < f.k,
        (f.inners c).Mv ≠ MM f.ln (word (named F r.named c)) (f.inners c).zo (f.inners c).zc ∨
        ∃ i < 5, ¬ Holds (entrySum f.MU f.M f.key) (claim f.MU f.M f.Cz f.ln c (f.inners c) i)

/-- Two bounds on the chance of `Miss F G`. They hold for every program `P` within the caps `q`, `d`, `n`, every initial
state `ψ` of mass 1, and every function `luck` that meets `Charges (foldGame F G)` and gives the error charged to a
call. If `Lift` holds, the chance is at most the square of `yBound N q d n (P.lucky ψ luck) a e`, for all positive
reals `a` and `e`. If `q = 0`, the chance is at most `P.lucky ψ luck` + (`N.β` + 1) n^2 `N.r2` / 2, with no need of
`Lift`. -/
def Bounds [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (G : Game T) (N : Nums) : Prop :=
  ∀ (Mem : Type) [Fintype Mem] (K : ℕ) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val Mem K) (ψ : Reg (Cell T) T.Val Mem K → ℂ) (q d n : ℕ),
    Charges (foldGame F G) luck → P.Caps q d n → mass ψ = 1 →
    (Lift → ∀ a e : ℝ, 0 < a → 0 < e →
      P.prob ψ (Miss F G) ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → P.prob ψ (Miss F G) ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2)

/-- The game `G` with inner proofs removed: `inner` and `isCom` never hold, and `kids` is always empty. It keeps all other
fields of `G`, among them `dig`, `cv` and `code`. -/
def noLeaves (G : Game T) : Game T :=
  { G with inner := fun _ => False, kids := fun _ => [], isCom := fun _ _ => False }

/-- Let `E` be a finite field of characteristic 2. If the game `G` meets `Rules G N` and the reader `F` meets `F.Ok G N`,
then `foldGame F G` meets `Rules` with the same numbers `N`. So the rules for the fold's rounds are a conclusion and
not a hypothesis. -/
def FoldRulesStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (E : Type) [Field E] [Fintype E] [CharP E 2] (G : Game T)
    (F : Reader T E) (N : Nums), Rules G N → F.Ok G N → Rules (foldGame F G) N

/-- Let `E` be a finite field of characteristic 2, let the inputs of the hash form a finite type, and let its values form
a finite additive commutative group. If `Rules G N`, `F.Ok G N` and `N.Ok` hold, then `Bounds F G N` holds. This
bounds the chance of `Miss F G` for inner proofs and folds together, and `Rules G N` supplies what the bound needs of
inner proofs. -/
def FoldDefineStmt : Prop :=
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : Game T) (F : Reader T E) (N : Nums),
    Rules G N → F.Ok G N → N.Ok → Bounds F G N

/-- This states the bounds for the fold alone, with no hypothesis `Rules`. Let `E` be a finite field of characteristic 2,
let the inputs of the hash form a finite type, and let its values form a finite additive commutative group. Assume
that a random hash value gives each fixed digest under `G.dig` with chance at most `N.r2`, and each fixed chaining
value under `G.cv` with chance at most `N.cc`. Assume also `F.Ok G N` and `N.Ok`. Then `foldGame F (noLeaves G)` meets
`Rules` with the numbers `N`, and `Bounds F (noLeaves G) N` holds. -/
def FoldAloneStmt : Prop :=
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.Val] [AddCommGroup T.Val] (E : Type) [Field E]
    [Fintype E] [CharP E 2] (G : Game T) (F : Reader T E) (N : Nums),
    (∀ d, chance {u | G.dig u = d} ≤ N.r2) → (∀ k, chance {u | G.cv u = k} ≤ N.cc) →
    F.Ok G N → N.Ok → Rules (foldGame F (noLeaves G)) N ∧ Bounds F (noLeaves G) N

/-- The fixed numbers: a round error of 2^-218, a chance of 2^-507 to meet a given chaining value, a chance of 2^-448 to
meet a given digest, beta = 160, the given `n0`, and at most 911 rounds. -/
def tableOne (n0 : ℕ) : Nums := ⟨1 / 2 ^ 218, 1 / 2 ^ 507, 1 / 2 ^ 448, 160, n0, 911⟩

/-- Claims that the numbers of `tableOne` fit every pinned layout, over a field of 2^256 elements. For each `n0` of at
least 3, `tableOne n0` passes its tests. For each layout in `pins`, the draw of gamma and the rounds on the free
coordinates number `Cz + 24`, which is 43 or 45 and at most the round bound `R` of 911. For `k` equal to 1 or 4, the
error (6 k - 1)/2^256 charged to the draw of gamma is at most kappa = 2^-218. -/
def FoldPinsStmt : Prop :=
  (∀ n0, 3 ≤ n0 → (tableOne n0).Ok) ∧ ∀ MU M Cz ln mu sl cut n0 : ℕ,
    (MU, M, Cz, ln, mu, sl, cut) ∈ pins → (order MU M Cz).length + 1 = Cz + 24 ∧
    Cz + 24 ∈ [43, 45] ∧ Cz + 24 ≤ (tableOne n0).R ∧
    ∀ k ∈ [1, 4], ((6 * k - 1 : ℕ) : ℚ) / 2 ^ 256 ≤ (tableOne n0).κ

end Aggregate.Iop.FoldGame
