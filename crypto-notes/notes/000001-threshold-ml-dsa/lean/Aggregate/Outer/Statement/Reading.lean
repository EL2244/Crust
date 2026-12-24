import Aggregate.Outer.Statement.Cells
import Aggregate.Outer.Statement.Levels
import Aggregate.Outer.Statement.OpeningByRuns
import Aggregate.Outer.Statement.Queries
/-! # Soundness of the outer verifier's check, system by system

This module builds a verifier from any check that reads committed rows by tree number. It states that this verifier is
sound round by round if the first message commits tree 1, the error bounds are not negative, the draws are fair, later
trees come in order and in their rounds, and the check is doomed whenever the extractor finds no witness in the rows
of tree 1. It then casts the outer verifier's check as such a reading, with the opening's trees numbered as in section
3 of specs/aggregate-proof-system.md, and states its round-by-round soundness for one system under premises on steps 3
to 6 and on the parameters of the levels. It looks up a system's parameters by its byte, gives an idle verifier to a
byte outside `Levels.classes`, and fixes the numbers of the soundness bound. It ends by stating this bound for the 24 listed
systems together, given the premise on steps 3 to 6 for each system, in one form under the quantum bound `ObLift` and
in another for programs with `q` equal to 0, which needs no such bound. -/
open Aggregate.Iop.Compile Compressed

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

/-- One system's check, as a walk that reads committed rows by tree number. `q` is the check on a key list and first
message, `items` parses a message, `number` maps an index to its tree number, `row` reads a row of that tree, and
`lines` holds the error bound of each round. The other fields pass to the verifier: `commits` gives the round that
commits a tree, `depth` its depth, `rowLen` its row length, `root` its Merkle root in a round's message, `kd` a value
of the sort `T.CV` read from a message, `wit` the witness relation and `ext` the extractor. -/
structure Reading (T : Sorts) (U Row : Type) where
  q : T.Keys → T.Msg → FlatQ U T.Y Row Unit
  items : T.Msg → ℕ → U
  number : ℕ → Compile.Tree
  row : ℕ → T.Row → Row
  lines : List ℚ
  commits : Compile.Tree → Option RoundNumber
  depth : Compile.Tree → Fin 256
  rowLen : T.Msg → Compile.Tree → ℕ
  root : RoundNumber → T.Msg → Compile.Tree → T.Dig
  kd : T.Msg → T.CV
  wit : T.Keys → T.Msg → T.Wit → Prop
  ext : T.Keys → T.Msg → (Index → T.Row) → T.Wit

variable {T : Sorts} {U Row : Type}

/-- Row `x` of a tree lies at leaf `x`, taken modulo 2^32. -/
def leaf (x : ℕ) : Index := Fin.ofNat (2 ^ 32) x

namespace Reading
variable (c : Reading T U Row) (fill : T.Row)

/-- The rows of the check's trees after the messages `ms`. Row `x` of tree `j` is `row j` applied to the words at leaf `x`
of tree `number j` in the message of the round that commits that tree. If no round commits the tree, or that round has
not come yet, `row j` is applied to the fixed row `fill` instead. -/
def words (ms : List (Flat T)) (j x : ℕ) : Row :=
  c.row j (((c.commits (c.number j)).bind fun i => ms[i.val]?).elim fill
    fun m => m.words (c.number j) (leaf x))

/-- The rows that the check has hashed, as the check reads them. Row `x` of tree `j` is `row j` applied to the hashed row
at leaf `x` of tree `number j`. Where no row was hashed, `row j` is applied to the fixed row `fill`. -/
def hashed (rows : Compile.Tree → Index → Option T.Row) (j x : ℕ) : Row :=
  c.row j ((rows (c.number j) (leaf x)).getD fill)

/-- The transcript with each message replaced by its parsed items. The challenges stay as they are. -/
def parsed (tr : List (T.Msg × T.Y)) : List ((ℕ → U) × T.Y) := tr.map fun a => (c.items a.1, a.2)

/-- The transcript with each message cut down to its clear part `msg`. The committed words are dropped. -/
def clear (tr : List (Flat T × T.Y)) : List (T.Msg × T.Y) := tr.map fun a => (a.1.msg, a.2)

/-- The verifier that the check defines, with one round for each entry of `lines`. On a transcript with a first message,
`accepts` holds if the walk of `q` for that message accepts on the full words, and `checks` holds if it accepts on the
hashed rows and every place that it reads has a hashed row; both fail on an empty transcript. A prefix is doomed if it
is empty, or if the tree that the walk leaves is doomed under the remaining lines. -/
noncomputable def V : Verifier T where
  rounds := c.lines.length
  line i := c.lines.getD i 0
  commits := c.commits
  depth := c.depth
  rowLen := c.rowLen
  root := c.root
  kd := c.kd
  accepts l tr m := ∃ a ∈ tr.head?,
    (c.q l a.1.msg).Accepts (c.words fill (tr.map Prod.fst)) (c.parsed (clear tr)) (c.items m)
  checks l tr m rows := ∃ a ∈ tr.head?,
    (c.q l a.1).Accepts (c.hashed fill rows) (c.parsed tr) (c.items m) ∧
    ∀ p ∈ (c.q l a.1).places (c.hashed fill rows) (c.parsed tr) (c.items m),
      rows (c.number p.1) (leaf p.2) ≠ none
  wit := c.wit
  doomed l tr := ∀ a ∈ tr.head?, DoomedBy (fun _ => True) (c.lines.drop tr.length)
    (((c.q l a.1.msg).walk (c.words fill (tr.map Prod.fst)) (c.parsed (clear tr))).iop.tree
      (c.words fill (tr.map Prod.fst)))
  ext := c.ext

/-- `Timed` holds for an interaction and a round counter `r` if each `commit` node commits tree `j` in round `r`, which
must be the round that `commits` names for `number j`. Each challenge node advances the counter by one. Send and read
nodes keep it, and finished nodes hold trivially. -/
def Timed : Iop Row Unit → ℕ → Prop
  | .done _, _ => True
  | .send _ k, r => ∀ m, Timed (k m) r
  | .commit j _ k, r => (∃ i ∈ c.commits (c.number j), i.val = r) ∧ ∀ m, Timed (k m) r
  | .chal _ _ k, r => ∀ x, Timed (k x) (r + 1)
  | .read _ _ _ k, r => ∀ rows, Timed (k rows) r

end Reading

/-- This statement claims that the verifier `V` of any reading `c` meets the round-by-round premise `RB` and the exactness
property `Exact`. It assumes that tree number 0 is tree 1, that message 0 commits tree 1, and that every line is
non-negative. It also assumes that each check is fair, reads trees in order from tree 1, and is `Timed` from round 0.
Finally, whenever the extractor fails on a message 0, the check's tree on any words whose tree 0 matches that
message's tree 1 must be doomed under the lines. -/
def WalkRbStmt : Prop :=
  ∀ (T : Sorts) (U Row : Type) [Fintype T.Y] [Nonempty T.Y] (c : Reading T U Row) (fill : T.Row),
    c.number 0 = 1 → c.commits 1 = some 0 → (∀ x ∈ c.lines, 0 ≤ x) →
    (∀ l m, (c.q l m).Fair ∧ (c.q l m).iop.Ordered 1 ∧ c.Timed (c.q l m).iop 0) →
    (∀ l (m : Flat T) ws, (∀ x, ws 0 x = c.row 0 (m.words 1 (leaf x))) →
      ¬ (c.V fill).Finds l m → DoomedBy (fun _ => True) c.lines ((c.q l m.msg).iop.tree ws)) →
    (c.V fill).RB ∧ (c.V fill).Exact

/-- The sorts `T` with the witness changed to an optional table over `K`. So the extractor returns a table or nothing. -/
abbrev sorts (T : Sorts) (K : Type) : Sorts := { T with Wit := Option (ℕ → K) }

/-- The tree number of level `i` of the opening. Level 0 is tree 1, and level i > 0 is tree 15 + i, taken modulo 256. -/
def treeOf (i : ℕ) : Compile.Tree := if i = 0 then 1 else Fin.ofNat 256 (15 + i)

/-- The least level below `nl` whose tree number is `t`. It is none if there is no such level. -/
def levelOf (nl : ℕ) (t : Compile.Tree) : Option ℕ := (List.range nl).find? fun i => treeOf i = t

/-- The round whose message holds the Merkle root of level `i`, when steps 3 to 6 take `F` rounds. Level 0's root lies in
message 0. Level i > 0's root lies in round F + s - 1, where s sums 2 k + 1 over levels 0 to i - 1. -/
def commitAt (F : ℕ) (lvs : List Lv) (i : ℕ) : ℕ :=
  if i = 0 then 0 else F + ((lvs.take i).map fun l => 2 * l.k + 1).sum - 1

/-- The depth of level `i`'s tree: the count of variables n_i left after levels 0 to i, plus the rate of level `i`. So
level `i` has 2^depth rows. -/
def depthAt (kd : Kind) (i : ℕ) : ℕ :=
  lastVars kd.mu (kd.levels.take (i + 1)) + (kd.levels[i]?).elim 0 Lv.rate

/-- The count of 64-bit words in a row of level `i`. It is `cols` at level 0, and 2 * 2^k at a higher level with k folds,
since a row then holds 2^k elements of E2 with two limbs each. -/
def wordsAt (cols : ℕ) (kd : Kind) (i : ℕ) : ℕ :=
  if i = 0 then cols else (kd.levels[i]?).elim 0 fun l => 2 * 2 ^ l.k

/-- `placesAt` counts the positions (tree, height, index) of all trees in a transcript. It sums 2^(depth + 1) - 1 over the
levels, which is the node count of a full binary tree with 2^depth rows at each level. -/
def placesAt (kd : Kind) : ℕ :=
  ((List.range kd.levels.length).map fun i => 2 ^ (depthAt kd i + 1) - 1).sum

/-- What one system's check holds beside its parameters. `front` is steps 3 to 6 of the outer verifier on the key list and
first message, `fl` holds one error bound for each of its rounds, `cols` counts the committed columns at level 0, and
`wit` says that a table over `K` is a witness. `q` is the check as a walk, `items` parses a message, `rowK` and `rowE`
read a row as words of `K` or elements of `E`, and `root` and `kd` are the verifier fields of those names. -/
structure OuterCheck (T : Sorts) (U K E : Type) where
  front : T.Keys → T.Msg → Prot (E × (ℕ → E))
  fl : List ℚ
  cols : ℕ
  wit : T.Keys → T.Msg → (ℕ → K) → Prop
  q : T.Keys → T.Msg → FlatQ U T.Y (ℕ → E) Unit
  items : T.Msg → ℕ → U
  rowK : T.Row → ℕ → K
  rowE : T.Row → ℕ → E
  root : RoundNumber → T.Msg → Compile.Tree → T.Dig
  kd : T.Msg → T.CV

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Fintype E]

namespace OuterCheck
variable (c : OuterCheck T U K E) (nz : ℕ) (cm : ℕ → K) (kd : Kind)

/-- A row of tree 1 as words of `K`. Every column from `cols` on reads as zero. -/
def first (r : T.Row) (t : ℕ) : K := if t < c.cols then c.rowK r t else 0

/-- The table `W` lies in the list of candidate witnesses decoded from the rows of tree 1 at the first level. `W` is also
a witness for the key list `l` and first message `m`. -/
def Holds (l : T.Keys) (m : T.Msg) (rows : Index → T.Row) (W : ℕ → K) : Prop :=
  (∃ lv ∈ kd.levels.head?, W ∈ Candidates cm kd.mu lv fun x => c.first (rows (leaf x))) ∧ c.wit l m W

/-- The check of a system with parameters `kd`, as a `Reading`. Tree `j` is `treeOf j`, rows of tree 1 are mapped from `K`
into `E`, and each level's tree is committed in the round `commitAt` with depth `depthAt`, row length `wordsAt` and
round bounds from `linesCheck`. The extractor returns some table that satisfies `Holds`, or none if there is none. -/
noncomputable def reading : Reading (sorts T K) U (ℕ → E) where
  q := c.q
  items := c.items
  number := treeOf
  row i r := if i = 0 then fun t => algebraMap K E (c.first r t) else c.rowE r
  lines := linesCheck (Fintype.card E) nz kd c.fl
  commits t := (levelOf kd.levels.length t).map fun i =>
    Fin.ofNat (2 ^ 16) (commitAt c.fl.length kd.levels i)
  depth t := (levelOf kd.levels.length t).elim 0 fun i => Fin.ofNat 256 (depthAt kd i)
  rowLen _ t := (levelOf kd.levels.length t).elim 0 (wordsAt c.cols kd)
  root := c.root
  kd := c.kd
  wit l m w := ∃ W ∈ w, c.wit l m W
  ext l m rows := if h : ∃ W, c.Holds cm kd l m rows W then some h.choose else none

/-- `Ok` says that every line in `fl` lies between 0 and `κ`, and that for each key list and message 0 the check `q` is
fair. It also says that the interaction of `q` equals `outerCheckQ` on the front, with `cm` mapped into `E`, and that
the front has `fl.length` rounds. For the first level, every table `W` that vanishes from `cols * 2^(mu - k)` on and
is no witness must leave the front doomed at the lines `fl`, for the event that the sum of `W y` against the front's
weights equals its claimed value. -/
def Ok [Fintype T.Y] [Nonempty T.Y] (κ : ℚ) : Prop :=
  (∀ x ∈ c.fl, 0 ≤ x ∧ x ≤ κ) ∧ ∀ l m, (c.q l m).Fair ∧
    (c.q l m).iop = outerCheckQ nz (fun x => algebraMap K E (cm x)) kd (c.front l m) ∧
    Rounds (c.front l m) c.fl.length ∧ ∀ lv ∈ kd.levels.head?, ∀ W : ℕ → K,
      (∀ y, c.cols * 2 ^ (kd.mu - lv.k) ≤ y → W y = 0) → ¬ c.wit l m W → DoomedBy
        (fun o => ∑ y ∈ range (2 ^ kd.mu), o.2 y * algebraMap K E (W y) = o.1) c.fl (c.front l m)

end OuterCheck

/-- This statement assumes a non-empty list of at most 241 levels, `nz` at least 2, levels that meet `levelsOk`, `cm`
injective below 2^27, `c.Ok`, and at most 2^16 rounds. Under these assumptions the opening check's verifier meets `RB`
and `Exact`, its lines lie between 0 and `κ`, and each round commits at most two trees. It has at most `placesAt`
positions, and the extractor succeeds exactly when the list of candidate witnesses of tree 1's rows holds a witness.
Each check is `Timed` from round 0, and a check accepts only after exactly `V.rounds` rounds. -/
def JointRbStmt : Prop :=
  ∀ (T : Sorts) (U K E : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    [Fintype T.Y] [Nonempty T.Y] (c : OuterCheck T U K E) (nz : ℕ) (cm : ℕ → K) (kd : Kind) (κ : ℚ)
    (fill : T.Row), kd.levels ≠ [] → kd.levels.length ≤ 241 → 2 ≤ nz →
    levelsOk (Fintype.card E) nz κ kd.mu kd.levels → Set.InjOn cm (Set.Iio (2 ^ 27)) →
    c.Ok nz cm kd κ →
    let V := (c.reading nz cm kd).V fill
    V.rounds ≤ 2 ^ 16 →
    V.RB ∧ V.Exact ∧ (∀ i < V.rounds, 0 ≤ V.line i ∧ V.line i ≤ κ) ∧
      (∀ i, Set.encard {t | V.commits t = some i} ≤ 2) ∧
      Set.encard {p | V.Placed p} ≤ placesAt kd ∧
      (∀ l m, V.Finds l m ↔ ∃ W, c.Holds cm kd l m.msg (m.words 1) W) ∧
      (∀ l m, (c.reading nz cm kd).Timed (c.q l m).iop 0) ∧
      ∀ l tr m rows, V.checks l tr m rows → tr.length = V.rounds

/-- The parameters of the system that a system byte names, looked up in `Levels.classes`. A byte outside that list, such as each byte of section 10 of specs/aggregate-proof-system.md,
gives none. -/
def kindOf (b : Cls) : Option Kind := Levels.classes.lookup b.val

/-- The verifier for a byte that names no system. It has no round and commits no tree. It accepts and checks nothing, and
it dooms every prefix. -/
def idle (V : Verifier T) : Verifier T :=
  { V with
    rounds := 0
    commits := fun _ => none
    accepts := fun _ _ _ => False
    checks := fun _ _ _ _ => False
    doomed := fun _ _ => True }

/-- The game `G` with its verifiers replaced and its other fields kept. A byte `b` that names a system of `Levels.classes` gets the verifier
built from `c b`, the map `cm` and the parameters of that system, with five sample points and the fixed row `G.fill`.
Any other byte gets an `idle` verifier, which accepts nothing. -/
noncomputable def game (G : Game (sorts T K)) (c : Cls → OuterCheck T U K E) (cm : ℕ → K) :
    Game (sorts T K) :=
  { G with V := fun b => (kindOf b).elim (idle (G.V b)) fun kd => ((c b).reading 5 cm kd).V G.fill }

/-- The game accepts some run `r` on the recorded calls `R`, and the extractor has nothing to return for it. The rows of
tree 1 are read from the measured database `D`. No table in the list of candidate witnesses of these rows is a witness
for the key list and message 0 of `r`. -/
def Lost (G : Game (sorts T K)) (c : Cls → OuterCheck T U K E) (cm : ℕ → K)
    (R D : DB (Cell (sorts T K)) T.Val) : Prop :=
  ∃ r, (game G c cm).Accepted R r ∧ ∀ kd ∈ kindOf r.chain.cls, ∀ W,
    ¬ (c r.chain.cls).Holds cm kd r.list r.chain.start.msg
      (((game G c cm).flat D r.chain.start).words 1) W

/-- The game accepts some run `r` on the recorded calls `R`, and no table at all is a witness for the key list and message
0 of `r`. -/
def Unsound (G : Game (sorts T K)) (c : Cls → OuterCheck T U K E) (cm : ℕ → K)
    (R : DB (Cell (sorts T K)) T.Val) : Prop :=
  ∃ r, (game G c cm).Accepted R r ∧ ∀ W, ¬ (c r.chain.cls).wit r.list r.chain.start.msg W

/-- The numbers of the soundness bound for at most `R` rounds: an error of 2^-142 a round, and chances 2^-512 and 2^-256
for a chaining value and a digest. The number 2 bounds the digests that one input holds: the children of a node, or the roots in a round's message. The last number, 167,772,157,
is the largest count of tree positions over the systems. -/
def nums (R : ℕ) : NumsFR := ⟨1 / 2 ^ 142, 1 / 2 ^ 512, 1 / 2 ^ 256, 2, R, 167772157⟩

/-- Let `E` be a field of characteristic 2 with 2^128 elements over `K`, let `cm` be injective below 2^27, let each digest
have chance at most 2^-256 and each chaining value at most 2^-512, and let the drawn stream be uniform. Let each
system meet `Ok` with five sample points and round errors of at most 2^-142, in at most `R` rounds, where `R` is at
most 2^16; then the game meets `Rules` at `nums R`. Assume further that `luck`, the error charged to a call, meets
`Charges`, that the program `P` keeps the caps `q`, `d`, `h`, and that the state `ψ` has mass 1. Under the quantum
bound `ObLift`, the measured chance of `Lost` and the chance of `Unsound` are each at most the square of `yFR (nums R)
q d h (P.lucky ψ luck) a e`, for all positive `a` and `e`. If `q` is 0, then without `ObLift` the measured chance of
`Lost` is at most `P.lucky ψ luck` + `h`^2 / 2^257. -/
def JointEndStmt : Prop :=
  ∀ (T : Sorts) (U K E W : Type) [Field K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    [Fintype (Cell (sorts T K))] [Fintype T.Val] [Fintype T.Y] [Nonempty T.Y] [Fintype W]
    [AddCommGroup T.Val] (G : Game (sorts T K)) (c : Cls → OuterCheck T U K E) (cm : ℕ → K) (R n : ℕ)
    (luck : DB (Cell (sorts T K)) T.Val → Cell (sorts T K) → ℚ)
    (P : Prog (Cell (sorts T K)) T.Val W n) (ψ : Reg (Cell (sorts T K)) T.Val W n → ℂ) (q d h : ℕ),
    Fintype.card E = 2 ^ 128 → Set.InjOn cm (Set.Iio (2 ^ 27)) →
    (∀ x, chance {u | G.dig u = x} ≤ 1 / 2 ^ 256) → (∀ x, chance {u | G.cv u = x} ≤ 1 / 2 ^ 512) →
    (∀ y, chance {u | G.stream u = y} = 1 / Fintype.card T.Y) → R ≤ 2 ^ 16 →
    (∀ b, ∀ kd ∈ kindOf b, (c b).Ok 5 cm kd (1 / 2 ^ 142) ∧ ((game G c cm).V b).rounds ≤ R) →
    Rules (game G c cm) (nums R) ∧
    ((game G c cm).Charges luck → P.Caps q d h → mass ψ = 1 →
      (ObLift → ∀ a e : ℝ, 0 < a → 0 < e →
        measured P ψ (Lost G c cm) ≤ yFR (nums R) q d h (P.lucky ψ luck) a e ^ 2 ∧
        P.prob ψ (Unsound G c cm) ≤ yFR (nums R) q d h (P.lucky ψ luck) a e ^ 2) ∧
      (q = 0 → measured P ψ (Lost G c cm) ≤ P.lucky ψ luck + h ^ 2 / 2 ^ 257))

end Aggregate.Iop.CompileOuter
