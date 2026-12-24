import Aggregate.Inner.Statement.FoldGame
/-! # Tree of shards, path check and the parts of the soundness game for one inner proof

This module models the tree of shards that Register builds over the shard
descriptors, as in steps 7 and 8 of registration in section 5 of
specs/moraine-two-layer.md. `PathStmt` states that, under `Index.Ok` and
for a shard of the tree with a commitment, a path of full height which
climbs to the recorded root starts from that commitment unless the
recorded calls hold a clash. The module then defines the parts of a
soundness game on one inner proof of an aggregate: the bundle that the
program names, the rules in `Played`, the ties in `Shown` that the
circuit gives, and the named `Premises`. These definitions serve items 2
to 4 of the outer relation in section 8 of specs/moraine-two-layer.md. -/
open Compressed

open Classical Aggregate.Iop.Oracle Aggregate.Iop.FoldGame Aggregate.Iop.MessageClaim Aggregate.Iop.ClaimFold

namespace Aggregate.Iop.Events

variable {T : Sorts} {E : Type} [Field E]

/-- The shape of the tree of shards. `Com` is the type of a shard's commitment together with its prefix, and `shard` and
`index` are the hash labels of a descriptor and of a node. `desc` gives the input words of a descriptor's hash, `node`
gives the input words of a node's hash from its two children in order, and `zero` is the digest of a shard with no
key. -/
structure Index (T : Sorts) where
  Com : Type
  (shard index : T.Lab)
  desc : Com → T.Ws
  node : T.Dig → T.Dig → T.Ws
  zero : T.Dig

/-- The inner hash's inputs fix what they encode: `desc` is injective, and `node a b` determines both `a` and `b`. So a
descriptor's input fixes its commitment, and a node's input fixes its two children. -/
def Index.Ok (X : Index T) : Prop :=
  Function.Injective X.desc ∧ ∀ a b a' b', X.node a b = X.node a' b' → a = a' ∧ b = b'

/-- The data of one run of Register on a key list. `salt` is the list's salt, and `depth` is the height of the tree of
shards. `com t` is the commitment of shard `t`, or none if the shard has no key, and `word t p` is the list of words
of the row or node at position `p` of the tree of shard `t`'s key table. -/
structure Call (X : Index T) where
  salt : T.Salt
  depth : ℕ
  com : ℕ → Option X.Com
  word : ℕ → Pos → T.Ws

variable (G : Game T) (D : DB (Cell T) T.Val) {X : Index T}

/-- The digest that the database `D` records for one call of the inner hash, with salt `salt`, label `lab` and input words
`ws`. It is none if `D` holds no such call. -/
def digOf (salt : T.Salt) (lab : T.Lab) (ws : T.Ws) : Option T.Dig :=
  (D (.hash salt lab ws)).map G.dig

/-- Node `i` at height `l` of the tree of shards that the call `R` builds, read from the digests that `D` records. At
height 0, a shard with no key gives `zero`, and any other shard gives the digest of its descriptor. A node above is
the digest of its children `2 i` and `2 i + 1`, and the result is none if any needed call is unrecorded. -/
def regDig (R : Call X) : ℕ → ℕ → Option T.Dig
  | 0, t => (R.com t).elim (some X.zero) fun c => digOf G D R.salt X.shard (X.desc c)
  | l + 1, i => (regDig R l (2 * i)).bind fun a => (regDig R l (2 * i + 1)).bind fun b =>
      digOf G D R.salt X.index (X.node a b)

/-- The digest that a path reaches from commitment `com` of shard `t`, read from the digests that `D` records under
`salt`. With no siblings it is the digest of the descriptor of `com`, and each sibling in the list, highest first,
hashes with the current digest into a node. Bit `ss.length` of `t` puts the current digest on the right if it is set
and on the left otherwise, and the result is `none` if some cell is not recorded. -/
def climb (salt : T.Salt) (com : X.Com) (t : ℕ) : List T.Dig → Option T.Dig
  | [] => digOf G D salt X.shard (X.desc com)
  | s :: ss => (climb salt com t ss).bind fun cur =>
      digOf G D salt X.index (if t.testBit ss.length then X.node s cur else X.node cur s)

/-- A path that reaches the registered `top` names the registered commitment, or `D` holds a clash. The hypotheses are
that `X.Ok` holds, shard `t < 2^R.depth` has a commitment in the registration call `R`, and `free` has `R.depth`
siblings. If the tree of `R` has the top `root` and the climb from `com` along the bits of `t` also gives `root`, then
`R.com t = some com` or `G.system.ST D` holds. -/
def PathStmt : Prop :=
  ∀ (T : Sorts) (G : Game T) (D : DB (Cell T) T.Val) (X : Index T) (R : Call X) (com : X.Com)
    (t : ℕ) (free : List T.Dig) (root : T.Dig), X.Ok → free.length = R.depth → t < 2 ^ R.depth →
    R.com t ≠ none → regDig G D R R.depth 0 = some root → climb G D R.salt com t free = some root →
    R.com t = some com ∨ G.system.ST D

/-- Each row or node that `rows` gives at a position is a recorded hash call whose digest resolves at the start of the
chain `ch`. At a cap position, this digest is the matching entry of the cap that some prefix of `ch` sends at that
round. At a child position, it is the matching child digest in the words of its parent, which `rows` also gives. -/
def Hashed (ch : Chain T) (rows : Pos → Option T.Ws) : Prop :=
  ∀ p ws, rows p = some ws → ∃ dg, G.Resolves D ch.start p dg ws ∧
    match p with
    | .cap i e => ∃ pre ∈ ch.prefixes, pre.round = i ∧ (G.caps pre)[e]? = some dg
    | .kid p' k => ∃ ws', rows p' = some ws' ∧ (G.kids ws')[k]? = some dg

/-- The words that a prover names in the soundness game. `call` is the registration call, `f` the fold of claims with its
system and message digests, and `shard`, `weight`, `msgList` and `dg` give each inner proof's shard, bitmap weight,
message list and message digest. `salt`, `root` and `acc` are the statement's salt, `top` and accumulator. `c` names
one inner proof, with its commitment `com`, the siblings `free` of its path, the transcripts `inner` and `fold` of
that inner proof and of the fold, and its hashed rows `rows`; `rest` holds all other words, with the trapdoor. -/
structure Bundle (E : Type) (X : Index T) (A : Type) where
  call : Call X
  f : Fold T E
  (shard weight : ℕ → ℕ)
  msgList : ℕ → List T.Txt
  salt : T.Salt
  root : T.Dig
  dg : ℕ → T.Dig
  acc : (Fin (f.MU + f.M + 6) → E) × E
  c : ℕ
  com : X.Com
  free : List T.Dig
  (inner fold : Chain T)
  rows : Pos → Option T.Ws
  rest : A

/-- The parts of the soundness game that no other module defines. `rows` says that the circuit's conditions on the path,
the inner verifier and the fold hold for the bundle's words and a hash that agrees with `D`; `valid` says that the
trapdoor is valid, and `ok` that inner proof `c` is correct on the keys and pairs of its shard, read from the
registered key table. `levels` gives the height of the tree of shards for a system's size class, `com` reads a
commitment from a transcript's start cell, and `passes` and `left` say that the native inner verifier passes its tests
on a message list and give the claims it leaves. -/
structure Snd (E : Type) (X : Index T) (A : Type) where
  rows : DB (Cell T) T.Val → Bundle E X A → Prop
  (valid ok : Bundle E X A → Prop)
  levels : Pinned T E → ℕ
  com : Start T → X.Com
  passes : Bundle E X A → List (Option T.Val) → T.Val → List T.Txt → Prop
  left : Bundle E X A → List (Option T.Val) → T.Val → InnerClaims E

variable {A : Type} (F : Reader T E) (S : Snd E X A) (b : Bundle E X A)

/-- The rules that a bundle `b` obeys, and the calls that `D` records. `named` says, for each `c < b.f.k`, that the
shard's number is below 2^depth, the shard has a commitment, the bitmap's weight lies from 1 to 2^ln - 16, the message
list has that length, and `D` records `b.dg c` as the digest of its code under the call's salt; it omits the
verifier's refusal of a set bit past the shard's keys. `words` and `sameClass` say that the system is one of
`F.systems`, the salt is the call's, `b.root` is the recorded root of the call's tree of shards, `b.c < b.f.k`, and
the system's number of tree levels is the call's depth. `runs` says that `D` records the climb from `b.com`, the
transcripts of the fold and of inner proof `b.c` with their last cells, and the hash of each row or node of `b.rows`
at a position with a shape. `reg` applies when that inner proof starts under the call's salt with the call's
commitment of its shard: the call's word for the shard is then `G.derived` for this start, and it satisfies `Hashed`
at the positions of the commitment. -/
structure Played : Prop where
  named : ∀ c < b.f.k, b.shard c < 2 ^ b.call.depth ∧ b.call.com (b.shard c) ≠ none ∧
    1 ≤ b.weight c ∧ b.weight c ≤ 2 ^ b.f.ln - 16 ∧ (b.msgList c).length = b.weight c ∧
    digOf G D b.call.salt G.msgLab (G.code (b.msgList c)) = some (b.dg c)
  words : b.f.toPinned ∈ F.systems ∧ b.salt = b.call.salt ∧
    regDig G D b.call b.call.depth 0 = some b.root ∧ b.c < b.f.k
  sameClass : S.levels b.f.toPinned = b.call.depth
  runs : (climb G D b.call.salt b.com (b.shard b.c) b.free).isSome ∧ G.Linked D b.fold ∧
    (D b.fold.last).isSome ∧ G.Linked D b.inner ∧ (D b.inner.last).isSome ∧
    ∀ p ws lab l, b.rows p = some ws → G.shape b.inner.start p = some (lab, l) →
      (D (.hash b.inner.start.salt lab ws)).isSome
  reg : b.inner.start.salt = b.call.salt → b.call.com (b.shard b.c) = some (S.com b.inner.start) →
    G.derived b.inner.start (b.call.word (b.shard b.c)) ∧ Hashed G D (.first b.inner.start) fun p =>
      if G.isCom b.inner.start p then some (b.call.word (b.shard b.c) p) else none

/-- What the circuit's rows imply for the challenger's native runs on a bundle `b`. `salts` and `path` say that the
transcripts of inner proof `b.c` and of the fold start under the statement's salt, and that the path has one sibling
for each level of the system and climbs from `b.com` to `b.root` under that salt. `inner` says that the start of
`b.inner` is that of an inner proof, with commitment `b.com`, the named weight, the one message digest `b.dg b.c` and
room for 2^ln - 16 signers. `fold` says that the start of `b.fold` is not that of an inner proof, has the tag `F.tag`,
and opens with the count 6 k, the system's key, the statement's k message digests and the inner proofs' claims; that
`b.fold.round` is the length of `order`; and that, at a recorded last value, the accumulator has the fold's final
point and passes its closing test. `native` says that `b.inner` satisfies `G.runs` and that `b.rows` satisfies
`Hashed`; at a recorded last value, the folded claims of proof `b.c` agree with `S.left` but for `Mv`, and the native
tests pass on each message list of the named weight with digest `b.dg b.c` whose message table takes the value `Mv` at
the drawn point. -/
structure Shown : Prop where
  salts : b.inner.start.salt = b.salt ∧ b.fold.start.salt = b.salt
  path : b.free.length = S.levels b.f.toPinned ∧
    climb G D b.salt b.com (b.shard b.c) b.free = some b.root
  inner : G.inner b.inner.start ∧ S.com b.inner.start = b.com ∧ G.weight b.inner.start = b.weight b.c ∧
    G.msgPtrs b.inner.start = [b.dg b.c] ∧ G.room b.inner.start = 2 ^ b.f.ln - 16
  fold : ¬ G.inner b.fold.start ∧ b.fold.start.tag = F.tag ∧
    F.opening b.fold.start.msg = some ⟨6 * b.f.k, b.f.name, b.f.dgs, b.f.inners⟩ ∧
    b.f.dgs = (List.range b.f.k).map b.dg ∧
    b.fold.round = (order b.f.MU b.f.M b.f.Cz).length ∧ ∀ u, D b.fold.last = some u →
      let s := state F b.f b.fold (b.fold.vals D) (F.draw u)
      b.acc.1 = s.Q ∧ b.acc.2 * ClaimFold.weight b.f.S s.γ b.f.P s.Q = s.claim
  native : G.runs b.inner ∧ Hashed G D b.inner b.rows ∧
    ∀ u, D b.inner.last = some u → let L := S.left b (b.inner.vals D) u
      b.f.inners b.c = { L with Mv := (b.f.inners b.c).Mv } ∧ ∀ ρ, ρ.length = b.weight b.c →
        digOf G D b.inner.start.salt G.msgLab (G.code ρ) = some (b.dg b.c) →
        MM b.f.ln (word (ρ.map F.bytes)) L.zo L.zc = (b.f.inners b.c).Mv →
        S.passes b (b.inner.vals D) u ρ

/-- The first five claims that `L` leaves for inner proof `b.c` hold. Each is true on the extension Tab of the system's
tables, under the key `b.f.key`, as section 10 of specs/aggregate-inner-proof.md places them. -/
def Five (L : InnerClaims E) : Prop :=
  ∀ i < 5, Holds (entrySum b.f.MU b.f.M b.f.key) (claim b.f.MU b.f.M b.f.Cz b.f.ln b.c L i)

/-- Three hypotheses, each for every database `D` and bundle `b` with `Played` and `S.rows D b`. `fidelity` is the
fidelity of the circuit: `Shown` holds. `accept` says that, for any cell values `vals` and `u` and any message list,
`G.accepts` holds of the run of `b.inner` if the native tests pass on them and the five claims on fixed tables that
`S.left` gives at these values are true. It is asked only for a derived word `com` and for opened rows that hold `com`
at the commitment's positions and extend `b.rows`. `good` says that `S.ok b` holds if `S.valid b` holds, `b.com` is
the call's commitment of the shard, and `G.holds` is true of the start of `b.inner`, the call's word for that shard and
the named message list. -/
structure Premises : Prop where
  fidelity : ∀ D b, Played G D F S b → S.rows D b → Shown G D F S b
  accept : ∀ D b, Played G D F S b → S.rows D b → ∀ vals u ρ, S.passes b vals u ρ →
    Five b (S.left b vals u) → ∀ com opened, G.derived b.inner.start com →
    (∀ p, G.isCom b.inner.start p → opened p = some (com p)) →
    (∀ p ws, b.rows p = some ws → opened p = some ws) → G.accepts ⟨b.inner, [ρ], com, opened⟩ vals u
  good : ∀ D b, Played G D F S b → S.rows D b → S.valid b → b.call.com (b.shard b.c) = some b.com →
    G.holds b.inner.start (b.call.word (b.shard b.c)) [b.msgList b.c] → S.ok b

end Aggregate.Iop.Events
