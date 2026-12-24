import Quantum.Proof.Compressed.DefineDefs
/-! # Counting bad chains in the record of hash calls

This module states the counts behind the bound on the chance that the recorded inputs of the hash hold a clash or a
bad chain, where a cell is one input of the hash. The first part works over any family of chains on a database of
recorded cells, and defines clashes, the counts for each cell, programs with classical and superposed calls of the
hash, and the bound y. It then states that the counts give the row and column bounds, states a bound for programs with
no quantum call, and states the bound for quantum calls, which `Aggregate.Outer.Proof.Quantum.Whole` proves. The second part builds the cells, the chains of
calls, the positions in trees and the view of a chain. These model the hash calls and transcripts of the inner hash in
section 2 of specs/aggregate-proof-system.md, and they serve the proof of security alone. -/
open Compressed

open Classical

namespace Aggregate.Iop.Oracle

variable {C V W : Type} {K : ℕ}

/-- The three kinds of inputs of the hash. A `round` input is a round of a transcript, a `tree` input hashes a row or node
of a Merkle tree, and a `msgList` input hashes the code of a message list. -/
inductive Kind
  | round | tree | msgList

/-- What the counts read of inputs of the hash and of chains, where `Label`, `Key` and `Ch` are the types of labels, keys
and chains. `label` gives an input's label, `key` the digest or next chaining value that a value yields at an input,
and `kind` the input's kind. For a chain, `last` gives its last input, `rd` the set of inputs that it reads in a
database, and `bad` whether it is bad there. -/
structure System (C V : Type) where
  (Label Key Ch : Type)
  label : C → Label
  key : C → V → Key
  kind : C → Kind
  last : Ch → C
  rd : DB C V → Ch → Set C
  bad : DB C V → Ch → Prop

/-- `S.ST D` holds if `D` has a clash: two distinct recorded cells with one label whose values give one key. -/
def System.ST (S : System C V) (D : DB C V) : Prop :=
  ∃ c c' u u', c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ S.label c = S.label c' ∧
    S.key c u = S.key c' u'

/-- The database `D` is in the failure set if it holds a clash (`S.ST D`), or if it holds no clash and some chain is bad
in it. -/
def System.PP (S : System C V) (D : DB C V) : Prop := S.ST D ∨ (¬ S.ST D ∧ ∃ ch, S.bad D ch)

/-- Writing value `u` at cell `j` of `D` creates a bad chain `ch`. The database `D.put j u` has no clash, `ch` is bad in
it, and `j` lies in the set of cells that `ch` reads there. -/
def System.Edge (S : System C V) (D : DB C V) (j : C) (u : V) (ch : S.Ch) : Prop :=
  ¬ S.ST (D.put j u) ∧ S.bad (D.put j u) ch ∧ j ∈ S.rd (D.put j u) ch

/-- The chance, over a uniform value `u`, that writing `u` at cell `j` of `D` gives a database with no clash in which some
chain whose last cell is `j` is bad and reads `j`. -/
noncomputable def System.lastChance [Fintype V] (S : System C V) (D : DB C V) (j : C) : ℚ :=
  chance {u | ∃ ch, S.Edge D j u ch ∧ S.last ch = j}

/-- The constants of the counts. `κ` bounds the error charged to a last round, `cc` the chance that a value meets a given
chaining value, and `r2` the chance that a value meets a given digest. `β` is the most tree pointers in one input,
`n0` the most tree positions of a chain, and `R` the most rounds. -/
structure Nums where
  (κ cc r2 : ℚ)
  (β n0 R : ℕ)

/-- The constants meet what the counts need. `N.κ` and `N.cc` are nonnegative, and 4 * `N.cc` is at most `N.r2`. `N.β` is
at least 4, and `N.n0` is at least 3. -/
def Nums.Ok (N : Nums) : Prop := 0 ≤ N.κ ∧ 0 ≤ N.cc ∧ 4 * N.cc ≤ N.r2 ∧ 4 ≤ N.β ∧ 3 ≤ N.n0

/-- The number of inputs of kind `k` in the read set `S.rd D ch` of chain `ch`, possibly infinite. -/
noncomputable def System.count (S : System C V) (D : DB C V) (ch : S.Ch) (k : Kind) : ℕ∞ :=
  Set.encard {c | c ∈ S.rd D ch ∧ S.kind c = k}

/-- The bounds for single inputs of the hash that system `S` meets under the constants `N`. `keys` bounds by `N.r2` the
chance that a value gives a fixed key at an input, `inside` says that a bad chain reads only recorded inputs, among
them its last input, which has kind `round`, and `lemmaL` says that, with no clash, dropping an input outside a
chain's read set keeps its badness and its read set. For an unrecorded input `j`, four fields bound the chance of a
value with `S.Edge` for some chain: `last` by `N.κ` over chains whose last input is `j`, and, if `D` has at most s
inputs, `inner` by s * `N.cc` at a round input over chains whose last input is not `j`, `tree` by `N.β` * s * `N.r2`
at a tree input, and `msgList` by s * `N.r2` at a message-list input. `parents` says that, with no clash, a bad chain
reads at most `N.R` round inputs, and either at most `N.n0` tree inputs and at most one message-list input, or no tree
input and at most four message-list inputs. `removal` takes a database `E` with no clash, a chain bad in `E` and an
unrecorded `j`, and bounds the chance that a value at `j` gives no clash and puts `j` in that chain's read set by
`N.n0` * `N.r2` at a tree input and by 0 elsewhere. -/
structure Meets [Fintype V] (S : System C V) (N : Nums) : Prop where
  keys : ∀ j k, chance {u | S.key j u = k} ≤ N.r2
  inside : ∀ D ch, S.bad D ch →
    S.last ch ∈ S.rd D ch ∧ S.kind (S.last ch) = .round ∧ ∀ c ∈ S.rd D ch, D c ≠ none
  lemmaL : ∀ (D : DB C V) ch j, ¬ S.ST D → j ∉ S.rd D ch →
    (S.bad (D.drop j) ch ↔ S.bad D ch) ∧ S.rd (D.drop j) ch = S.rd D ch
  last : ∀ (D : DB C V) j, D j = none → S.lastChance D j ≤ N.κ
  inner : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .round →
    chance {u | ∃ ch, S.Edge D j u ch ∧ S.last ch ≠ j} ≤ s * N.cc
  tree : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .tree →
    chance {u | ∃ ch, S.Edge D j u ch} ≤ N.β * s * N.r2
  msgList : ∀ (D : DB C V) j s, D j = none → D.AtMost s → S.kind j = .msgList →
    chance {u | ∃ ch, S.Edge D j u ch} ≤ s * N.r2
  parents : ∀ D ch, ¬ S.ST D → S.bad D ch → S.count D ch .round ≤ N.R ∧
    ((S.count D ch .tree ≤ N.n0 ∧ S.count D ch .msgList ≤ 1) ∨
      (S.count D ch .tree = 0 ∧ S.count D ch .msgList ≤ 4))
  removal : ∀ (E : DB C V) ch j, ¬ S.ST E → S.bad E ch → E j = none →
    chance {u | ¬ S.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} ≤
      if S.kind j = .tree then N.n0 * N.r2 else 0

/-- `weight S N x s ch j` is the weight given to the creation of cell `j` for the chain `ch`, in a database of at most `s`
cells. It is `N.κ * x / (x - 1)` if `j` is the last cell of `ch`. Otherwise it is `x * s * N.cc` for a round cell,
`N.β * s * N.r2` for a tree cell and `s * N.r2` for a cell of a message list. -/
noncomputable def weight (S : System C V) (N : Nums) (x : ℚ) (s : ℕ) (ch : S.Ch) (j : C) : ℚ :=
  if j = S.last ch then N.κ * x / (x - 1) else
    match S.kind j with
    | .round => x * s * N.cc
    | .tree => N.β * s * N.r2
    | .msgList => s * N.r2

/-- The row and column bounds on creation edges that the counting argument needs, for every `x > 1` and size bound `s`.
The field `row` bounds the sum of `weight` over any cells of `S.rd` of a bad chain, in a database without a clash, by
`N.κ * x / (x - 1) + x * N.R * s * N.cc + max (N.β * N.n0 + 1) 4 * s * N.r2`. The field `column` says that, for any
choice `pick` of one chain per database and an empty cell `j` of a database of at most `s` cells, each edge to the
picked chain has positive weight, and the sum of `1 / (card V * weight)` over these edges is at most 1. The field
`clashes` bounds by `s * N.r2` the chance that a new value at an empty cell of such a database clashes with a recorded
cell of the same label. The field `clashParents` says that a database with a clash has at most two cells whose removal
leaves no clash. -/
structure Rows [Fintype V] (S : System C V) (N : Nums) : Prop where
  row : ∀ (x : ℚ) (s : ℕ) D' ch (F : Finset C), 1 < x → ¬ S.ST D' → S.bad D' ch →
    (∀ j ∈ F, j ∈ S.rd D' ch) → ∑ j ∈ F, weight S N x s ch j ≤
      N.κ * x / (x - 1) + x * N.R * s * N.cc + max (N.β * N.n0 + 1) 4 * s * N.r2
  column : ∀ (x : ℚ) (s : ℕ) (pick : DB C V → S.Ch) (D : DB C V) j,
    1 < x → D j = none → D.AtMost s →
    (∀ u, S.Edge D j u (pick (D.put j u)) → 0 < weight S N x s (pick (D.put j u)) j) ∧
    ∑ u : V, (if S.Edge D j u (pick (D.put j u)) then
      1 / (Fintype.card V * weight S N x s (pick (D.put j u)) j) else 0) ≤ 1
  clashes : ∀ (D : DB C V) j s, D j = none → D.AtMost s →
    chance {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u} ≤ s * N.r2
  clashParents : ∀ D' : DB C V, S.ST D' → Set.encard {j | ¬ S.ST (D'.drop j)} ≤ 2

/-- For any cells, values, system `S` and constants `N`, the counts of `Meets S N` together with `N.Ok` give the row and
column bounds `Rows S N`. -/
def RowsStmt : Prop :=
  ∀ (C V : Type) [Fintype V] (S : System C V) (N : Nums), Meets S N → N.Ok → Rows S N

/-- A basis state of the program: `K` slots, each holding a cell and a value, and the program's own memory in `W`. -/
abbrev Reg (C V W : Type) (K : ℕ) := (Fin K → C) × (Fin K → V) × W

/-- A program of all parties. `stop` ends, `call c next` makes a classical call of the hash at `c` and goes on by `next`
of its value, and `layer slots next` calls the hash in superposition on the given slots. `act m op next` applies an
operation with `m` outcomes on the state and goes on by `next` of the measured outcome. -/
inductive Prog (C V W : Type) (K : ℕ) : Type
  | stop
  | call (c : C) (next : V → Prog C V W K)
  | layer (slots : Finset (Fin K)) (next : Prog C V W K)
  | act (m : ℕ) (op : Fin m → Matrix (Reg C V W K) (Reg C V W K) ℂ) (next : Fin m → Prog C V W K)

variable [Fintype C] [Fintype V] [Fintype W]

/-- `P.Caps q d n` holds if each branch of `P` makes at most `q` quantum calls in at most `d` layers and at most `n`
classical calls. The operators `op o` of each act satisfy sum over `o` of the adjoint of `op o` times `op o` = 1, so
they keep the norm. -/
def Prog.Caps : Prog C V W K → ℕ → ℕ → ℕ → Prop
  | .stop, _, _, _ => True
  | .call _ next, q, d, n => 1 ≤ n ∧ ∀ v, (next v).Caps q d (n - 1)
  | .layer slots next, q, d, n => slots.card ≤ q ∧ 1 ≤ d ∧ next.Caps (q - slots.card) (d - 1) n
  | .act _ op next, q, d, n =>
    ∑ o, (op o).conjTranspose * op o = 1 ∧ ∀ o, (next o).Caps q d n

/-- The squared norm of a state, the sum of the squared absolute values of its amplitudes, which is the chance of its
branch. -/
noncomputable def mass (ψ : Reg C V W K → ℂ) : ℝ := ∑ z, ‖ψ z‖ ^ 2

variable [AddCommGroup V]

/-- For one function `h`, the sum over branches, each weighted by its mass, of `atEnd` at the recorded database and of
`atCall` at each classical call on a cell not yet recorded. A classical call records `h c` at `c`, and a layer shifts
the value of each of its slots by `h` of that slot's cell. An act sums over its outcomes, each with the state that its
operator gives. -/
noncomputable def Prog.score (h : C → V) (atEnd : DB C V → ℝ) (atCall : DB C V → C → ℝ) :
    Prog C V W K → (Reg C V W K → ℂ) → DB C V → ℝ
  | .stop, ψ, D => atEnd D * mass ψ
  | .call c next, ψ, D => (if D c = none then atCall D c else 0) * mass ψ +
      (next (h c)).score h atEnd atCall ψ (D.put c (h c))
  | .layer slots next, ψ, D => next.score h atEnd atCall
      (fun z => ψ (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2)) D
  | .act _ op next, ψ, D => ∑ o, (next o).score h atEnd atCall ((op o).mulVec ψ) D

/-- The mean of `score` over all functions `h` from cells to values, starting from the empty database. -/
noncomputable def Prog.mean (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (atEnd : DB C V → ℝ)
    (atCall : DB C V → C → ℝ) : ℝ :=
  (∑ h : C → V, P.score h atEnd atCall ψ fun _ => none) / Fintype.card (C → V)

/-- The chance that the recorded database has the property `E` when the program stops. -/
noncomputable def Prog.prob (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (E : DB C V → Prop) : ℝ :=
  P.mean ψ (fun D => if E D then 1 else 0) fun _ _ => 0

/-- The mean sum of `luck D c` over the classical calls on cells `c` not yet recorded, with `D` the database before the
call. -/
noncomputable def Prog.lucky (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (luck : DB C V → C → ℚ) : ℝ :=
  P.mean ψ (fun _ => 0) fun D c => luck D c

/-- This statement bounds the case with no quantum call. Take a program with no quantum call and at most `n` classical
calls, started from a state of norm 1, under `Meets S N` and `N.Ok`. Suppose `luck`, the error charged to a call,
bounds `S.lastChance` at every empty cell. Then the chance that the recorded database has a clash or a bad chain
(`S.PP`) is at most the mean charged error `P.lucky ψ luck` plus `(N.β + 1) * n ^ 2 * N.r2 / 2`. -/
def ZeroStmt : Prop :=
  ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ) (S : System C V)
    (N : Nums) (luck : DB C V → C → ℚ) (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (d n : ℕ),
    Meets S N → N.Ok → (∀ (D : DB C V) j, D j = none → S.lastChance D j ≤ luck D j) →
    P.Caps 0 d n → mass ψ = 1 →
    P.prob ψ S.PP ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2

/-- The constant lam = (β n0 + 3) r2. -/
noncomputable def lam (N : Nums) : ℝ := (N.β * N.n0 + 3) * N.r2

/-- The constant r0 = sqrt(r2) sqrt(n0). -/
noncomputable def r0 (N : Nums) : ℝ := √N.r2 * √N.n0

/-- The amplitude bound at error `κ` for `q` quantum calls in `d` layers and `n` classical calls: sqrt(2 d' q ((sqrt(κ) +
sqrt(R s cc))^2 + lam (q/2 + n))) + q (sqrt(lam) + pi r0). Here s = q + n and d' = min(d, q). -/
noncomputable def amp (N : Nums) (q d n : ℕ) (κ : ℝ) : ℝ :=
  √(2 * min d q * q * ((√κ + √(N.R * (q + n) * N.cc)) ^ 2 + lam N * (q / 2 + n))) +
    q * (√(lam N) + Real.pi * r0 N)

/-- The term Z^2 = (β + 1)(2 (n0 + R + 1) + 4) n (q + n/2) r2, for `q` quantum and `n` classical calls. -/
noncomputable def zSq (N : Nums) (q n : ℕ) : ℝ :=
  (N.β + 1) * (2 * (N.n0 + N.R + 1) + 4) * n * (q + n / 2) * N.r2

/-- The bound y, with w = 1 + a + e, `xSq` the mean charged error and κ the constant `N.κ`: (w + e) amp(κ) + a amp(0) + w
r0 sqrt(n q) + sqrt(w (1 + e) xSq / a + w^2 Z^2 / e). Here `n` counts classical calls and `q` quantum calls in at most
`d` layers. -/
noncomputable def yBound (N : Nums) (q d n : ℕ) (xSq a e : ℝ) : ℝ :=
  (1 + a + e + e) * amp N q d n N.κ + a * amp N q d n 0 + (1 + a + e) * r0 N * √(n * q) +
    √((1 + a + e) * (1 + e) * xSq / a + (1 + a + e) ^ 2 * zSq N q n / e)

/-- This is the bound for programs with quantum calls. It is a premise in `DefineStmt`, and `Aggregate.Iop.Oracle.Flow.lift` in
`Aggregate.Outer.Proof.Quantum.Whole` proves it. It takes a program with at
most `q` quantum calls in at most `d` layers and at most `n` classical calls, a start state of norm 1, `a > 0`, `e >
0`, and `Meets S N`, `Rows S N` and `N.Ok`. It also asks that `luck D j` bound `S.lastChance` at `j` in every database
that holds the cells of `D` and leaves `j` empty. It claims that the chance that every such extension of the recorded
database has a clash or a bad chain is at most the square of `yBound N q d n (P.lucky ψ luck) a e`. -/
def Lift : Prop :=
  ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ) (S : System C V)
    (N : Nums) (luck : DB C V → C → ℚ) (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (q d n : ℕ)
    (a e : ℝ), Meets S N → Rows S N → N.Ok →
    (∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.lastChance D' j ≤ luck D j) →
    P.Caps q d n → mass ψ = 1 → 0 < a → 0 < e →
    P.prob ψ (fun D => ∀ D', D.Within D' → S.PP D') ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2

/-- The types that cells and values are made of: salts `Salt`, tags `Tag`, labels `Lab` (pairs of tag and dom), inputs of
hash cells `Ws`, messages of rounds `Msg`, chaining values `CV`, digests `Dig`, values of the hash `Val`, and signers'
messages `Txt`. -/
structure Sorts where
  (Salt Tag Lab Ws Msg CV Dig Val Txt : Type)

/-- The input of a transcript's start cell: its salt `salt`, its tag `tag` and its first message `msg`. -/
structure Start (T : Sorts) where
  salt : T.Salt
  tag : T.Tag
  msg : T.Msg

/-- A cell of the hash. `hash salt lab ws` is a call of the inner hash on the words `ws` under a salt and label, `start
st` is the first round of a transcript, and `step cv msg` is a later round with its chaining value and message. -/
inductive Cell (T : Sorts)
  | hash (salt : T.Salt) (lab : T.Lab) (ws : T.Ws)
  | start (st : Start T)
  | step (cv : T.CV) (msg : T.Msg)

/-- The inputs of a transcript: `first st` is its start cell, and `next ch cv msg` extends `ch` by a round cell with
chaining value `cv` and message `msg`. -/
inductive Chain (T : Sorts)
  | first (st : Start T)
  | next (ch : Chain T) (cv : T.CV) (msg : T.Msg)

/-- A position in a Merkle tree: `cap round entry` is an entry of the cap in the message of a round, and `kid p k` is
child `k` of the node at position `p`. -/
inductive Pos
  | cap (round entry : ℕ)
  | kid (p : Pos) (k : ℕ)

/-- The round whose message holds the cap above the position. -/
def Pos.round : Pos → ℕ
  | .cap i _ => i
  | .kid p _ => p.round

variable {T : Sorts}

/-- The input of the chain's start cell. -/
def Chain.start : Chain T → Start T
  | .first st => st
  | .next ch _ _ => ch.start

/-- The chain's last cell: the start cell for `first`, and the added round cell for `next`. -/
def Chain.last : Chain T → Cell T
  | .first st => .start st
  | .next _ k m => .step k m

/-- The number of the chain's last round, where the start cell has round 0. -/
def Chain.round : Chain T → ℕ
  | .first _ => 0
  | .next ch _ _ => ch.round + 1

/-- The chain and each chain that it extends, longest first. Their last cells are the chain's cells. -/
def Chain.prefixes : Chain T → List (Chain T)
  | .first st => [.first st]
  | .next ch k m => .next ch k m :: ch.prefixes

/-- The values that `D` records at the chain's cells but the last, latest first. They hold the challenges drawn so far. -/
def Chain.vals (D : DB (Cell T) T.Val) : Chain T → List (Option T.Val)
  | .first _ => []
  | .next ch _ _ => D ch.last :: ch.vals D

/-- What a test of badness reads of a chain. `chain` holds the chain, and `vals` holds a list of optional values of the
hash, where `none` marks an unrecorded one. `words` gives each tree position a set of word strings of type `T.Ws`, the
hashed words without salt or label, and `msgLists` gives each natural number a set of message lists. -/
structure View (T : Sorts) where
  chain : Chain T
  vals : List (Option T.Val)
  words : Pos → Set T.Ws
  msgLists : ℕ → Set (List T.Txt)

/-- What a run names and hashes: its chain `chain`, the message lists `named`, the words `com` under the commitment, and
the input `opened` that it hashes at each tree position, if any. -/
structure Run (T : Sorts) where
  chain : Chain T
  named : List (List T.Txt)
  com : Pos → T.Ws
  opened : Pos → Option T.Ws

/-- The fixed maps of the game, none of which reads a database: `dig` and `cv` read a digest and a chaining value from a
value, `len` gives the length of an input, and `msgLab` and `code` give the label and code of message lists. A start
cell fixes `inner` (an inner proof, else a fold of claims), the bitmap's `weight`, the most messages `room`, the
message-list digests `msgPtrs`, the label and length `shape` of each position that exists (none at other positions),
the positions `isCom` under the commitment and the test `derived` on their words, while `caps` gives the cap entries
in a chain's last message and `kids` the children in a node. `runs` says a verifier could run the chain, `before` and
`after` say a view is doomed before and after the last value, `ext` says the extractor succeeds, `line` is the error
of the chain's last round, `accepts` is the verifier's acceptance, and `holds` says an inner proof has a good table or
all claims of a fold are true. -/
structure Game (T : Sorts) where
  dig : T.Val → T.Dig
  cv : T.Val → T.CV
  len : T.Ws → ℕ
  msgLab : T.Lab
  code : List T.Txt → T.Ws
  inner : Start T → Prop
  weight : Start T → ℕ
  room : Start T → ℕ
  msgPtrs : Start T → List T.Dig
  shape : Start T → Pos → Option (T.Lab × ℕ)
  caps : Chain T → List T.Dig
  kids : T.Ws → List T.Dig
  isCom : Start T → Pos → Prop
  derived : Start T → (Pos → T.Ws) → Prop
  runs : Chain T → Prop
  before : View T → Prop
  after : View T → T.Val → Prop
  ext : View T → Prop
  line : Chain T → ℚ
  accepts : Run T → List (Option T.Val) → T.Val → Prop
  holds : Start T → (Pos → T.Ws) → List (List T.Txt) → Prop

namespace Game

variable (G : Game T) (D : DB (Cell T) T.Val)

/-- Every cell of the chain but the last is recorded in `D`, and its value gives the chaining value of the next cell. -/
def Linked : Chain T → Prop
  | .first _ => True
  | .next ch k _ => Linked ch ∧ ∃ u, D ch.last = some u ∧ G.cv u = k

/-- The digest `dg` at position `p` resolves to the input `ws`: the position has some label and the length of `ws`, `D`
records the hash cell of `ws` under the start cell's salt and that label, and its value gives `dg`. -/
def Resolves (st : Start T) (p : Pos) (dg : T.Dig) (ws : T.Ws) : Prop :=
  ∃ lab u, G.shape st p = some (lab, G.len ws) ∧ D (.hash st.salt lab ws) = some u ∧ G.dig u = dg

/-- The descent says which digest `dg` a position `p` holds. For a prefix `pre` of the chain, position `.cap pre.round e`
holds entry `e` of the caps in the last message of `pre`. Child `k` of a position holds entry `k` of the children of
an input that resolves a digest held at that position. -/
inductive Points (ch : Chain T) : Pos → T.Dig → Prop
  | cap {pre e dg} : pre ∈ ch.prefixes → (G.caps pre)[e]? = some dg →
      Points ch (.cap pre.round e) dg
  | kid {p dg ws k dg'} : Points ch p dg → G.Resolves D ch.start p dg ws →
      (G.kids ws)[k]? = some dg' → Points ch (.kid p k) dg'

/-- The inputs that resolve a digest held at position `p` in the descent of `ch`. Outside a clash there is at most one. -/
def words (ch : Chain T) (p : Pos) : Set T.Ws :=
  {ws | ∃ dg, G.Points D ch p dg ∧ G.Resolves D ch.start p dg ws}

/-- A message list is fit for a start cell if it has 1 to `room st` messages, and for an inner proof exactly as many as
the weight of its bitmap. -/
def Fit (st : Start T) (ρ : List T.Txt) : Prop :=
  1 ≤ ρ.length ∧ ρ.length ≤ G.room st ∧ (G.inner st → ρ.length = G.weight st)

/-- The fit message lists that message-list pointer `i` of `st` defines. `D` records the hash cell of the list's code
under the salt and the message-list label, and its value gives the digest at that pointer. -/
def msgLists (st : Start T) (i : ℕ) : Set (List T.Txt) :=
  {ρ | G.Fit st ρ ∧ ∃ u, D (.hash st.salt G.msgLab (G.code ρ)) = some u ∧
    (G.msgPtrs st)[i]? = some (G.dig u)}

/-- The view is what the doom predicates and the extractor read of `D` for the chain `ch`. It holds the chain itself, the
values `ch.vals D`, the words of its descent and the message lists that its start cell defines. -/
def view (ch : Chain T) : View T := ⟨ch, ch.vals D, G.words D ch, G.msgLists D ch.start⟩

/-- The cells that the chain reads: its own cells, the hash cells that resolve positions of its descent, and the
message-list cells of the message lists that its start cell defines. -/
def rd (ch : Chain T) : Set (Cell T) :=
  {c | (∃ pre ∈ ch.prefixes, c = pre.last) ∨
    (∃ p lab ws, ws ∈ G.words D ch p ∧ G.shape ch.start p = some (lab, G.len ws) ∧
      c = .hash ch.start.salt lab ws) ∨
    ∃ i, ∃ ρ ∈ G.msgLists D ch.start i, c = .hash ch.start.salt G.msgLab (G.code ρ)}

/-- For an inner proof, the words `com` are derived, and each position under the commitment resolves to its word of `com`
in the descent of the start cell. A fold of claims meets this for any `com`. -/
def ComIs (st : Start T) (com : Pos → T.Ws) : Prop :=
  G.inner st → G.derived st com ∧ ∀ p, G.isCom st p → com p ∈ G.words D (.first st) p

/-- The chain is linked in `D` and a verifier could run it. Each of its message-list pointers defines a message list, and
some words `com` meet `ComIs`. -/
def Ready (ch : Chain T) : Prop :=
  G.Linked D ch ∧ G.runs ch ∧
    (∀ i < (G.msgPtrs ch.start).length, (G.msgLists D ch.start i).Nonempty) ∧
    ∃ com, G.ComIs D ch.start com

/-- A chain is bad in `D` if it is ready, its view is doomed before the last value, and the extractor fails on the view of
its start cell. The last cell must also be recorded with a value that does not keep the doom. -/
def bad (ch : Chain T) : Prop :=
  G.Ready D ch ∧ G.before (G.view D ch) ∧ ¬ G.ext (G.view D (.first ch.start)) ∧
    ∃ u, D ch.last = some u ∧ ¬ G.after (G.view D ch) u

/-- This is the `System` of the game's cells and chains, with `Chain.last`, `G.rd` and `G.bad` as its last cell, cells
read and bad chains. A hash cell has the label `some lab` at any salt and input and gives the digest of its value,
while all other cells share the label `none` and give the next chaining value. Hash cells under the message-list label
have kind `.msgList`, other hash cells have kind `.tree`, and all other cells have kind `.round`. -/
noncomputable def system : System (Cell T) T.Val where
  Label := Option T.Lab
  Key := T.Dig ⊕ T.CV
  Ch := Chain T
  label
    | .hash _ lab _ => some lab
    | _ => none
  key
    | .hash _ _ _, u => .inl (G.dig u)
    | _, u => .inr (G.cv u)
  kind
    | .hash _ lab _ => if lab = G.msgLab then .msgList else .tree
    | _ => .round
  last := Chain.last
  rd := G.rd
  bad := G.bad

/-- `named` has one message list for each message-list pointer of `st`, and pointer `i` defines list `i` in `D`. -/
def Named (st : Start T) (named : List (List T.Txt)) : Prop :=
  named.length = (G.msgPtrs st).length ∧ ∀ i ρ, named[i]? = some ρ → ρ ∈ G.msgLists D st i

/-- A run is tied if its chain is linked and runnable, its named message lists fill all pointers, and for an inner proof
`com` is derived and opened at each position under the commitment. Each opened input also resolves a digest at its
position. At `.cap i e` that digest is entry `e` of the caps of a prefix of round `i`, and at `.kid p' k` it is child
`k` of the input opened at `p'`. -/
def Tied (r : Run T) : Prop :=
  G.Linked D r.chain ∧ G.runs r.chain ∧ G.Named D r.chain.start r.named ∧
    (G.inner r.chain.start → G.derived r.chain.start r.com ∧
      ∀ p, G.isCom r.chain.start p → r.opened p = some (r.com p)) ∧
    ∀ p ws, r.opened p = some ws → ∃ dg, G.Resolves D r.chain.start p dg ws ∧
      match p with
      | .cap i e => ∃ pre ∈ r.chain.prefixes, pre.round = i ∧ (G.caps pre)[e]? = some dg
      | .kid p' k => ∃ ws', r.opened p' = some ws' ∧ (G.kids ws')[k]? = some dg

/-- The run is tied, and `D` records a value at its last cell on which the verifier accepts, given the recorded values
before it. -/
def Accepted (r : Run T) : Prop :=
  G.Tied D r ∧ ∃ u, D r.chain.last = some u ∧ G.accepts r (r.chain.vals D) u

/-- The failure event on the database `D` holds in one of two cases. In the first, `D` contains a clash, that is, two
cells of one label with one digest (`G.system.ST D`). In the second, some accepted tied run fails `G.holds` on its
start, its words under `com` and its named message lists: an inner proof is accepted with no good table, or a fold of
claims is accepted with a false claim on the extension Tab + Msg of its message lists. -/
def Miss : Prop :=
  G.system.ST D ∨ ∃ r, G.Accepted D r ∧ ¬ G.holds r.chain.start r.com r.named

end Game

/-- The hypotheses on the game. `digs` and `cvs` bound the chance that a value gives a set digest by `r2` and a set
chaining value by `cc`, `code` makes the code injective on fit lists, `apart` keeps the message-list label off tree
positions, and `fields`, `rounds` and `places` bound caps and children by `β`, rounds by `R`, positions by `n0`, and
message-list pointers by one for an inner proof and four for a fold with no positions. `comFirst` puts the
commitment's cap in round 0, and `doomFirst`, `doomKeeps` and `doomRefuses` say that a failing extractor dooms the
first round, rounds keep doom, and a doomed transcript is refused. `doomLine` and `lines` bound the chance of leaving
doom by `line ch`, which is at most `κ` on runnable chains, and `extGives` says that a successful extractor makes the
claims true. -/
structure Rules [Fintype T.Val] (G : Game T) (N : Nums) : Prop where
  digs : ∀ d, chance {u | G.dig u = d} ≤ N.r2
  cvs : ∀ k, chance {u | G.cv u = k} ≤ N.cc
  code : ∀ st ρ ρ', G.Fit st ρ → G.Fit st ρ' → G.code ρ = G.code ρ' → ρ = ρ'
  apart : ∀ st p lab l, G.shape st p = some (lab, l) → lab ≠ G.msgLab
  fields : (∀ ch, (G.caps ch).length ≤ N.β) ∧ ∀ ws, (G.kids ws).length ≤ N.β
  rounds : ∀ ch, G.runs ch → ch.round + 1 ≤ N.R ∧ ∀ pre ∈ ch.prefixes, G.runs pre
  places : ∀ ch, G.runs ch → Set.encard {p | G.shape ch.start p ≠ none} ≤ N.n0 ∧
    (G.inner ch.start → (G.msgPtrs ch.start).length ≤ 1) ∧
    (¬ G.inner ch.start → (G.msgPtrs ch.start).length ≤ 4 ∧ ∀ p, G.shape ch.start p = none)
  comFirst : ∀ st p, G.isCom st p → p.round = 0
  doomFirst : ∀ D st, ¬ G.system.ST D → G.Ready D (.first st) → ¬ G.ext (G.view D (.first st)) →
    G.before (G.view D (.first st))
  doomKeeps : ∀ D ch k m u, ¬ G.system.ST D → G.Ready D (.next ch k m) → D ch.last = some u →
    G.after (G.view D ch) u → G.before (G.view D (.next ch k m))
  doomRefuses : ∀ D (r : Run T) u, ¬ G.system.ST D → G.Ready D r.chain →
    G.Named D r.chain.start r.named → (∀ p ws, r.opened p = some ws → ws ∈ G.words D r.chain p) →
    G.after (G.view D r.chain) u → ¬ G.accepts r (r.chain.vals D) u
  doomLine : ∀ D ch, ¬ G.system.ST D → G.Ready D ch → G.before (G.view D ch) →
    ¬ G.ext (G.view D (.first ch.start)) → chance {u | ¬ G.after (G.view D ch) u} ≤ G.line ch
  lines : ∀ ch, 0 ≤ G.line ch ∧ (G.runs ch → G.line ch ≤ N.κ)
  extGives : ∀ D st com named, ¬ G.system.ST D → G.Ready D (.first st) → G.ComIs D st com →
    G.Named D st named → G.ext (G.view D (.first st)) → G.holds st com named

/-- The statement assumes `Rules G N` and a database `D` with no clash. It claims that two linked chains with the same
last cell are equal, and that the cells of a linked chain are distinct. It also claims that at most one input resolves
a pointer at a given start, position and digest. Finally, it claims that `G.words` holds at most one input at each
position of a chain, and that `G.msgLists` defines at most one message list at each start and index. -/
def UniqueStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (G : Game T) (N : Nums) (D : DB (Cell T) T.Val),
    Rules G N → ¬ G.system.ST D →
    (∀ ch ch', G.Linked D ch → G.Linked D ch' → ch.last = ch'.last → ch = ch') ∧
    (∀ ch, G.Linked D ch → (ch.prefixes.map Chain.last).Nodup) ∧
    (∀ st p dg, {ws | G.Resolves D st p dg ws}.Subsingleton) ∧
    (∀ ch p, (G.words D ch p).Subsingleton) ∧ ∀ st i, (G.msgLists D st i).Subsingleton

/-- The statement assumes `Rules G N` and `N.Ok`, and claims that the system of the game meets the counts of `N`. It also
claims a bound for any database `D` and any chain linked in `D` whose last cell is not yet recorded. For such a chain,
the chance that the value of that last call makes the chain bad is zero if the extractor succeeds on the start cell's
view. Otherwise, this chance is at most the chain's round error `G.line ch`. -/
def StepStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (G : Game T) (N : Nums), Rules G N → N.Ok →
    Meets G.system N ∧ ∀ (D : DB (Cell T) T.Val) (ch : Chain T), D ch.last = none → G.Linked D ch →
      G.system.lastChance D ch.last ≤ if G.ext (G.view D (.first ch.start)) then 0 else G.line ch

/-- The statement makes two claims for every game `G` and numbers `N` with `Rules G N`, and for every database `D`. First,
let `D` lie outside the event `G.system.PP`, and let `r` be a run with `G.Accepted D r`. Then the extractor succeeds
on the view of the chain's first input, and the message list that `r` names at place `i` is the only one in
`G.msgLists D r.chain.start i`. Also, each row or node that `r` hashes at a position `p` is the only input in `G.words
D r.chain p`. Second, if `G.Miss D` holds, then `G.system.PP D'` holds for every database `D'` with `D.Within D'`. -/
def AcceptStmt : Prop :=
  ∀ (T : Sorts) [Fintype T.Val] (G : Game T) (N : Nums) (D : DB (Cell T) T.Val), Rules G N →
    (∀ r, ¬ G.system.PP D → G.Accepted D r → G.ext (G.view D (.first r.chain.start)) ∧
      (∀ i ρ, r.named[i]? = some ρ → G.msgLists D r.chain.start i = {ρ}) ∧
      ∀ p ws, r.opened p = some ws → G.words D r.chain p = {ws}) ∧
    (G.Miss D → ∀ D', D.Within D' → G.system.PP D')

/-- `luck` is nonnegative. It charges a classical call at a cell at least the `line` of each chain that ends there, in any
clash-free database holding the recorded cells where the chain is ready, its last cell is unrecorded and the extractor
fails. -/
def Charges (G : Game T) (luck : DB (Cell T) T.Val → Cell T → ℚ) : Prop :=
  (∀ D j, 0 ≤ luck D j) ∧ ∀ (D D' : DB (Cell T) T.Val) (ch : Chain T), D.Within D' →
    ¬ G.system.ST D' → D' ch.last = none → G.Ready D' ch →
    ¬ G.ext (G.view D' (.first ch.start)) → G.line ch ≤ luck D ch.last

/-- The statement assumes `Rules G N` and `N.Ok`, and that `luck` charges each call an error per `Charges G luck`. It also
assumes that the program `P` meets the caps `q`, `d`, `n`, and that `ψ` is an initial state of mass 1. Under the
premise `Lift`, for all `a` and `e` greater than 0, it bounds the chance of `G.Miss` by the square of `yBound N q d n
(P.lucky ψ luck) a e`. When `q` is zero, it bounds that chance by `P.lucky ψ luck` plus (`N.β` + 1) times `n` squared
times `N.r2`, divided by 2. -/
def DefineStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype W] [AddCommGroup T.Val]
    (K : ℕ) (G : Game T) (N : Nums) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val W K) (ψ : Reg (Cell T) T.Val W K → ℂ) (q d n : ℕ),
    Rules G N → N.Ok → Charges G luck → P.Caps q d n → mass ψ = 1 →
    (Lift → ∀ a e : ℝ, 0 < a → 0 < e →
      P.prob ψ G.Miss ≤ yBound N q d n (P.lucky ψ luck) a e ^ 2) ∧
    (q = 0 → P.prob ψ G.Miss ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2)

end Aggregate.Iop.Oracle
