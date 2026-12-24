import Rust.OwnKeysBoard.Funs
import Refine.OwnKeysHash.Statement
import Refine.Mldsa.Statement
import Refine.Mldsa.Statement.Listed
/-! # The board of an epoch

The claims are on src/board.rs. Opens, Takes and Salts say which batches count and under which salt, and Earliest and Along say that the
order of calls plays no part. Offers says what a party posts, Lists which announcements each table is made from, and Votes, Calls and Reads what a
board and its tables give. Tied, Honest and Shown follow from them. Mixes is on the two hashes that take a lasting secret. Signatures are
those of FIPS 204, and the digest of the committee, the salt and these two hashes are cSHAKE256, while the other hashes and the KEM are any
functions that the outside calls compute.

That a state is reached by these calls alone rests on Rust's privacy. A signature covers the hash of a batch, so that it names epoch, plan,
salt and items only short of a collision. No claim prices a forged signature or a collision, joins a board to the secrecy game or its salt
to the uniform salt of the search, says that 2f + 1 posts in time give a table, that take accepts what a signer wrote, or that a hashed
root or hedge is hidden. The places of
posts, the seed, the epoch number of a vote, that the plan was final at its height, and that a reader gives all posts and closes a stage
at its height are the caller's. A vote key may be weak, or known to
others. Allocation never fails here, while a board holds all tables of its epoch, about 1,600 bytes for each party and view (over 13 GB at the caps), and a
sender fills a whole board to seal to one view. -/
noncomputable section
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)
open Refine.Mldsa (par used read)
open Refine.OwnKeysHash (ascii strings stream Input)

/-- The functions that the outside calls of a board compute. -/
structure Funs where
  (valid : Key → Bool) (context : Bytes → U64 → Long) (table batch : Bytes → Long) (release : Word → Long → ℕ → Word)
  (announce : Long → ℕ → Word → Word) (key : Long → Word → ℕ → Word → Key)
structure Funs.Are (F : Funs) (X : Ext) : Prop where
  valid : ∀ e, X.ext_valid_key e = ok (F.valid e)
  context : ∀ s u, Short s → X.hash_context s u = ok (F.context (bytes s.val) u)
  table : ∀ s, Short s → X.hash_table s = ok (F.table (bytes s.val))
  batch : ∀ s, Short s → X.hash_batch s = ok (F.batch (bytes s.val))
  release : ∀ root cx j, X.hash_release root cx j = ok (F.release root cx j.val)
  announce : ∀ cx j r, X.hash_announce cx j r = ok (F.announce cx j.val r)
  key : ∀ cx salt j r, ∃ s, X.hash_seed cx salt j r = ok s ∧ X.ext_public_key s = ok (F.key cx salt j.val r)

abbrev Batches := List (alloc.vec.Vec U8)
/-- The fields whose hash names the committee: the length of a vote key, the four heights, the name of the seed, and the keys in order. -/
def members (set : mldsa.params.Set) (c : board.Cutoffs) (source : Bytes) (keys : List Bytes) : List Bytes :=
  le 8 (par set).pkLen :: le 8 c.plan.val :: le 8 c.digests.val :: le 8 c.salt.val :: le 8 c.keys.val :: source :: keys
/-- The epoch holds this hash, and the plan takes a seed just if it names one. -/
def Names (p : board.Plan) (source : Bytes) : Prop := (p.seeded ↔ source ≠ []) ∧
  bytes p.epoch.committee.val = read (stream "committee" (members p.set p.cutoffs source (owned p.keys.val))) 0 64
/-- One to 2^16 views above 0 that increase. -/
def Planned (views : List U64) : Prop := views ≠ [] ∧ (nats views).IsChain (· < ·) ∧ views.length ≤ 2 ^ 16 ∧ ∀ u ∈ views, 0 < u.val
/-- The heights for plan, digests, salt and keys rise, but that those for digests and salt may be equal if there is no seed. -/
def Ordered (c : board.Cutoffs) (seeded : Prop) : Prop :=
  c.plan.val < c.digests.val ∧ c.digests.val ≤ c.salt.val ∧ c.salt.val < c.keys.val ∧ (seeded → c.digests ≠ c.salt)
/-- The bytes of one item: a digest with no salt, and else a key. -/
def size (salt : Option Word) : ℕ := if salt.isSome then 1568 else 32
variable (F : Funs) {N : ℕ}
/-- The batch has one item for each planned view, party j's vote key passes the test on listed keys, and sig signs under it the hash of
epoch, plan, salt and items. -/
def Valid (p : board.Plan) (j : ℕ) (salt : Option Word) (items sig : Bytes) : Prop :=
  items.length = p.views.val.length * size salt ∧ Mldsa.Filled (par p.set) (bytes p.keys.val[j]!.val) ∧ Fips204.verify (par p.set) Fips204.real used (bytes p.keys.val[j]!.val)
    (bytes (F.batch (batchString p.epoch j salt p.views.val items)).val) sig (ascii "own-key-timelock/batch") = some (some true)
/-- Each party has no batch, or one of the right length for which some signature exists. First ties it to a post. -/
def Counted (p : board.Plan) (salt : Option Word) (l : Batches) : Prop :=
  l.length = p.epoch.n.val ∧ ∀ j < l.length, l[j]!.val = [] ∨ ∃ sig, Valid F p j salt (bytes l[j]!.val) sig
/-- What a plan keeps. -/
structure Sound (p : board.Plan) : Prop where
  parties : 4 ≤ p.epoch.n.val ∧ p.epoch.n.val ≤ 128 ∧ p.keys.val.length = p.epoch.n.val
  named : ∃ source, Names p source
  plan : Planned p.views.val
  cutoffs : Ordered p.cutoffs p.seeded
  digests : Counted F p none p.digests.val
/-- What the first stage keeps, and what the second keeps. With no salt it holds no key. -/
def Begun (D : board.Digests) : Prop := Sound F D.plan ∧ D.seen.val.length = D.plan.epoch.n.val
def Keyed (K : board.Keys) : Prop := Sound F K.plan ∧ K.seen.val.length = K.plan.epoch.n.val ∧ match K.salt with
  | none => owned K.keys.val = .replicate K.plan.epoch.n.val []
  | some s => Counted F K.plan (some s) K.keys.val

/-- A batch as it stands on the chain. -/
structure Post where (party : ℕ) (place : board.Place) (items sig : Bytes)
def Before (a b : board.Place) : Prop := a.height.val < b.height.val ∨ a.height = b.height ∧ a.index.val < b.index.val
/-- The greatest place, at which no post counts. -/
def last : board.Place := ⟨core.num.U64.MAX, core.num.U64.MAX⟩
/-- The post is valid, and its height lies above that of the plan and at most at that for digests, or above that of the salt and at most at
that for keys. -/
def Counts (p : board.Plan) (salt : Option Word) (x : Post) : Prop := x.party < p.epoch.n.val ∧ Valid F p x.party salt x.items x.sig ∧
  if salt.isSome then p.cutoffs.salt.val < x.place.height.val ∧ x.place.height.val ≤ p.cutoffs.keys.val
  else p.cutoffs.plan.val < x.place.height.val ∧ x.place.height.val ≤ p.cutoffs.digests.val
/-- The batches of a stage, and their places. -/
abbrev Stage := List Bytes × List board.Place
def blank (n : ℕ) : Stage := (.replicate n [], .replicate n last)
def digestStage (D : board.Digests) : Stage := (owned D.plan.digests.val, D.seen.val)
def keyStage (K : board.Keys) : Stage := (owned K.keys.val, K.seen.val)
/-- A post is taken just if it counts and comes before the party's stored one. Then it is stored, and else nothing changes. -/
def Took (p : board.Plan) (salt : Option Word) (s : Stage) (x : Post) (b : Bool) (s' : Stage) : Prop :=
  (b ↔ Counts F p salt x ∧ ∃ y ∈ s.2[x.party]?, Before x.place y) ∧
    s' = if b then (s.1.set x.party x.items, s.2.set x.party x.place) else s
/-- Each party holds the items of an earliest post of L that counts, or none if no post counts. -/
def First (p : board.Plan) (salt : Option Word) (L : List Post) (s : Stage) : Prop := ∀ j < p.epoch.n.val,
  let C (x : Post) := x ∈ L ∧ x.party = j ∧ Counts F p salt x ∧ Before x.place last
  (s.1[j]? = some [] ∧ s.2[j]? = some last ∧ ∀ x, ¬ C x) ∨
    ∃ x, C x ∧ s.1[j]? = some x.items ∧ s.2[j]? = some x.place ∧ ∀ y, C y → ¬ Before y.place x.place
/-- The salt is zero if the plan names no seed, and else the hash of epoch and seed, if the seed has at least 24 bytes and is not zero. -/
def saltOf (p : board.Plan) (seed : Bytes) : Option Bytes := if ¬ p.seeded then some (.replicate 32 0)
  else if 24 ≤ seed.length ∧ ∃ x ∈ seed, x ≠ 0 then some (read (stream "salt" [epochBytes p.epoch, seed]) 0 32) else none
/-- Party j's release, digests and keys from its root. -/
def releaseOf (p : board.Plan) (j : ℕ) (root : Word) (u : U64) : Word := F.release root (F.context (epochBytes p.epoch) u) j
def digestsOf (p : board.Plan) (j : ℕ) (root : Word) : Bytes :=
  p.views.val.flatMap fun u => bytes (F.announce (F.context (epochBytes p.epoch) u) j (releaseOf F p j root u)).val
def keysOf (p : board.Plan) (salt : Word) (j : ℕ) (root : Word) : Bytes :=
  p.views.val.flatMap fun u => bytes (F.key (F.context (epochBytes p.epoch) u) salt j (releaseOf F p j root u)).val
/-- The batch holds these items, with the message that Valid reads. -/
def Holds (p : board.Plan) (j : ℕ) (salt : Option Word) (items : Bytes) (b : board.Batch) : Prop :=
  bytes b.items.val = items ∧ items.length = p.views.val.length * size salt ∧
    b.message = F.batch (batchString p.epoch j salt p.views.val items)
/-- Item number a of a batch. -/
def item {α : Type} (n a : ℕ) (x : List α) : List α := (x.drop (n * a)).take n
/-- A party with both batches announces their items at place a, and another party announces nothing. -/
def Announced (K : board.Keys) (a : ℕ) (an : List (Option table.Entry)) : Prop := an.length = K.plan.epoch.n.val ∧ ∀ j < an.length,
  if K.plan.digests.val[j]!.val = [] ∨ K.keys.val[j]!.val = [] then an[j]! = none
  else ∃ e ∈ an[j]!, e.key.val = item 1568 a K.keys.val[j]!.val ∧ e.digest.val = item 32 a K.plan.digests.val[j]!.val
/-- The table of view u. -/
def tableAt (B : board.Board) (u : U64) : Option board.Planned := B.tables.val[B.views.val.idxOf u]?.join
/-- o is the table of the view whose release a vote of this kind and view carries, under the board's rule. -/
def Rides (B : board.Board) (vote : table.Vote) (view : U64) (o : Option board.Planned) : Prop :=
  ∃ c, table.carried B.rule vote view = ok c ∧ o = c.bind (tableAt B)

variable [X : Ext]
omit F in
/-- The board has the number, rule, size and views of the plan. Its table for a view is that of for_rule on the items at the view's place,
under the rule of the plan. -/
def Closed (K : board.Keys) (B : board.Board) : Prop := B.rule = K.plan.epoch.rule ∧ B.n = K.plan.epoch.n ∧ B.views = K.plan.views ∧
  B.tables.val.length = B.views.val.length ∧ B.number = K.plan.epoch.number ∧
  ∀ a u, K.plan.views.val[a]? = some u → ∃ o ∈ B.tables.val[a]?, match K.salt with
    | none => o = none
    | some s => ∃ an : Slice (Option table.Entry), Announced K a an.val ∧
        table.Table.for_rule K.plan.epoch u s an = ok (o.map (·.table)) ∧ ∀ t ∈ o, t.rule = K.plan.epoch.rule
/-- **A board opens** for no name of a seed or one of 48 bytes, 4 to 128 keys, a plan and heights in order, under the digest that Names
gives, with no batch. -/
def Opens : Prop := F.Are X → ∀ chain number rule set (keys : Slice (alloc.vec.Vec U8)) (views : Slice U64) c (source : Slice U8),
  (∀ k ∈ keys.val, k.val.length < 2 ^ 61) → board.Digests.new chain number rule set keys views c source ⦃ o => match o with
    | none => ¬ ((source.val = [] ∨ source.val.length = 48) ∧ 4 ≤ keys.val.length ∧ keys.val.length ≤ 128 ∧ Planned views.val ∧
        Ordered c (source.val ≠ []))
    | some D => Begun F D ∧ D.plan.epoch.chain = chain ∧ D.plan.epoch.number = number ∧ D.plan.epoch.rule = rule ∧ D.plan.set = set ∧
        D.plan.keys.val = keys.val ∧ D.plan.views.val = views.val ∧ D.plan.cutoffs = c ∧ Names D.plan (bytes source.val) ∧
        digestStage D = blank keys.val.length ∧ (source.val = [] ∨ source.val.length = 48) ⦄
/-- **Each call of take follows Took,** on all bytes and in both stages, and changes nothing else. With no salt no key counts. -/
def Takes : Prop := F.Are X → ∀ (j : Usize) (y : board.Place) (items sig : Slice U8),
  let x : Post := ⟨j.val, y, bytes items.val, bytes sig.val⟩
  (∀ D, Begun F D → board.Digests.take D j y items sig ⦃ b D' => Begun F D' ∧ D'.plan = { D.plan with digests := D'.plan.digests } ∧
    Took F D.plan none (digestStage D) x b (digestStage D') ⦄) ∧
  ∀ K, Keyed F K → board.Keys.take K j y items sig ⦃ b K' => Keyed F K' ∧ K'.plan = K.plan ∧ K'.salt = K.salt ∧ match K.salt with
    | none => b = false ∧ K' = K
    | some s => Took F K.plan (some s) (keyStage K) x b (keyStage K') ⦄
omit X in
/-- **The earliest post counts, in each order of calls.** So two readers who gave the same posts, one at each place, hold the same
batches. Counts does not read the digests of a plan. -/
def Earliest : Prop := ∀ p salt, First F p salt [] (blank p.epoch.n.val) ∧
  (∀ L s x b s', First F p salt L s → Took F p salt s x b s' → First F p salt (x :: L) s') ∧
  (∀ L L' s s', (∀ x, x ∈ L ↔ x ∈ L') → (∀ x ∈ L, ∀ y ∈ L, x.place = y.place → x = y) → First F p salt L s → First F p salt L' s' →
    ∀ j < p.epoch.n.val, s.1[j]? = s'.1[j]?) ∧ ∀ d, Counts F { p with digests := d } salt = Counts F p salt
/-- The arguments of one call of take, and a list of such calls, the last one first. -/
abbrev Call := Usize × board.Place × Slice U8 × Slice U8
def post (c : Call) : Post := ⟨c.1.val, c.2.1, bytes c.2.2.1.val, bytes c.2.2.2.val⟩
omit F in
def runD (D : board.Digests) : List Call → Result board.Digests
  | [] => ok D
  | c :: l => do let D' ← runD D l; let r ← D'.take c.1 c.2.1 c.2.2.1 c.2.2.2; ok r.2
omit F in
def runK (K : board.Keys) : List Call → Result board.Keys
  | [] => ok K
  | c :: l => do let K' ← runK K l; let r ← K'.take c.1 c.2.1 c.2.2.1 c.2.2.2; ok r.2
/-- **Along each list of calls** from the start of a stage, the board holds the earliest posts that count. -/
def Along : Prop := F.Are X → ∀ l, (∀ D, Begun F D → digestStage D = blank D.plan.epoch.n.val → ∃ D', runD D l = ok D' ∧ Begun F D' ∧
    D'.plan = { D.plan with digests := D'.plan.digests } ∧ First F D'.plan none (l.map post) (digestStage D')) ∧
  ∀ K y, Keyed F K → keyStage K = blank K.plan.epoch.n.val → K.salt = some y → ∃ K', runK K l = ok K' ∧ Keyed F K' ∧ K'.plan = K.plan ∧
    K'.salt = K.salt ∧ First F K'.plan K'.salt (l.map post) (keyStage K')
omit X in
/-- **The first stage ends** with its digests, the salt of the seed and no key. -/
def Salts : Prop := ∀ D seed, Begun F D → Short seed → board.Digests.close D seed ⦃ K => Keyed F K ∧ K.plan = D.plan ∧
  K.salt.map (bytes ·.val) = saltOf D.plan (bytes seed.val) ∧ keyStage K = blank D.plan.epoch.n.val ⦄
/-- **What a party posts.** A root of zeros gives no digests. With no salt, or no digests that count for the place, no keys are due,
whatever the root. Otherwise a root gives keys if its digests are those that count, and else it is refused. -/
def Offers : Prop := F.Are X →
  (∀ D (j : Usize) root, Begun F D → board.Digests.batch D j root ⦃ o => if j.val < D.plan.epoch.n.val ∧ root ≠ (0 : Word)
    then ∃ b ∈ o, Holds F D.plan j.val none (digestsOf F D.plan j.val root) b else o = none ⦄) ∧
  ∀ K (j : Usize) root, Keyed F K → board.Keys.batch K j root ⦃ r => match K.salt with
    | none => r = .Err .NotDue
    | some s => if K.plan.epoch.n.val ≤ j.val ∨ K.plan.digests.val[j.val]!.val = [] then r = .Err .NotDue
      else if bytes K.plan.digests.val[j.val]!.val = digestsOf F K.plan j.val root
      then ∃ b, r = .Ok b ∧ Holds F K.plan j.val (some s) (keysOf F K.plan s j.val root) b else r = .Err .Root ⦄
/-- **The second stage ends** with a table or none for each view, and a board gives the table of a view of its epoch. Equal epochs, views, salts and
batches give equal tables. -/
def Lists : Prop := F.Are X → (∀ K, Keyed F K → board.Keys.close K ⦃ B => Closed K B ⦄) ∧
  (∀ (B : board.Board) e u, B.tables.val.length = B.views.val.length →
    B.table e u = ok (if e = B.number then tableAt B u else none)) ∧
  ∀ (K K' : board.Keys) B B', K.plan.epoch = K'.plan.epoch → K.plan.views = K'.plan.views → K.salt = K'.salt →
    (∀ j < K.plan.epoch.n.val, K.plan.digests.val[j]!.val = K'.plan.digests.val[j]!.val) →
    (∀ j < K.plan.epoch.n.val, K.keys.val[j]!.val = K'.keys.val[j]!.val) → Closed K B → Closed K' B' → ∀ u, tableAt B u = tableAt B' u
variable (k : MlKem) (H : Oracles N)
/-- **The field of a vote** is that of the table whose view it carries, and zero if there is none. Another epoch number is refused. -/
def Votes : Prop := F.Are X → ∀ (B : board.Board) (i : Usize) root r vote view, B.tables.val.length = B.views.val.length →
  B.carried vote view = table.carried B.rule vote view ∧ (∀ e ≠ B.number, B.field i root vote e view = ok none ∧
    B.check i vote e view r = ok false ∧ B.meets i vote e view r = ok false) ∧ ∃ o, Rides B vote view o ∧ match o with
  | none => B.field i root vote B.number view = ok (if i.val < B.n.val then some (0 : Word) else none) ∧
      B.check i vote B.number view r = ok (decide (i.val < B.n.val ∧ r = (0 : Word))) ∧ B.meets i vote B.number view r = ok false
  | some t => let m := model N t.table; Good N t.table → Runs X t.table.cx k H →
      B.field i root vote B.number view ⦃ y => ∀ z, y = some z ↔ ∃ j : Fin N, j = i.val ∧ let x := F.release root t.table.cx j
        if (m.entry j).isSome then Passes k H m j x ∧ z = x else z = (0 : Word) ⦄ ∧
      B.check i vote B.number view r ⦃ y => y = true ↔ ∃ j : Fin N, j = i.val ∧ if (m.entry j).isSome then Passes k H m j r else r = (0 : Word) ⦄ ∧
      B.meets i vote B.number view r ⦃ y => y = true ↔ ∃ j : Fin N, j = i.val ∧ ∃ e ∈ m.entry j, e.2 = H.announce (j, r) ⦄
omit F k H in
/-- **A table** seals unless the fresh bytes are zero, or the rule is InView and the threshold lies below the least that the sender names.
Its other calls pass through. -/
def Calls : Prop := ∀ t : board.Planned, (∀ label M (fresh : Long) (least : Usize), t.seal label M fresh least =
    if t.rule = .InView ∧ t.table.t.val < least.val ∨ ∀ x ∈ fresh.val, x.val = 0 then ok none
    else do let v ← «seal» t.table label M fresh; ok (some v)) ∧
  (∀ label given x reading, t.open label given x reading = «open» t.table label given x reading) ∧
  t.digest = ok t.table.d ∧ t.slots = ok t.table.slots ∧ t.threshold = ok t.table.t
omit F k H in
/-- **A board reads** bytes to a view of its epoch by the view's table, and refuses them if there is none. Another epoch number gets no verdict. -/
def Reads : Prop := ∀ (B : board.Board) e u label given x reading, B.tables.val.length = B.views.val.length →
  B.open e u label given x reading = if e ≠ B.number then ok none else match tableAt B u with
    | none => ok (some .Refuse)
    | some t => do let v ← «open» t.table label given x reading; ok (some v)

omit k H in
/-- **Each slot is tied to two posts.** The table is good, its context names epoch and view, and the digest and key of each slot are the
items for this view in two posts of this party that were given, one in each stage, and that count. -/
def Tied : Prop := F.Are X → ∀ K B u t L L' seen, K.plan.epoch.n.val = N → Closed K B → tableAt B u = some t →
  First F K.plan none L (owned K.plan.digests.val, seen) → First F K.plan K.salt L' (keyStage K) →
  Good N t.table ∧ t.table.cx = F.context (epochBytes K.plan.epoch) u ∧ K.salt = some t.table.salt ∧ ∃ a, K.plan.views.val[a]? = some u ∧
    ∀ j : Fin N, ∀ e ∈ (model N t.table).entry j, ∃ x ∈ L, ∃ y ∈ L', x.party = j ∧ y.party = j ∧ Counts F K.plan none x ∧
      Counts F K.plan K.salt y ∧ bytes e.1.val = item 1568 a y.items ∧ bytes e.2.val = item 32 a x.items
/-- **An honest field passes.** If the batches that count for a party are those of its root, each of its votes has a field that passes.
If one of them is missing, the field is zero and passes. -/
def Honest : Prop := F.Are X → ∀ K B (i : Usize) root vote view, K.plan.epoch.n.val = N → i.val < N → Closed K B →
  (∀ t, Rides B vote view (some t) → Runs X t.table.cx k H) →
  (bytes K.plan.digests.val[i.val]!.val = digestsOf F K.plan i.val root → (∀ s ∈ K.salt, bytes K.keys.val[i.val]!.val = keysOf F K.plan s i.val root) →
    ∃ z, B.field i root vote B.number view = ok (some z) ∧ B.check i vote B.number view z = ok true) ∧
  (K.plan.digests.val[i.val]!.val = [] ∨ K.keys.val[i.val]!.val = [] →
    B.field i root vote B.number view = ok (some (0 : Word)) ∧ B.check i vote B.number view (0 : Word) = ok true)
omit k H in
/-- **Under the late rule a release leaves only where the model lets it.** The code counts views from 1, and the model from 0. -/
def Shown : Prop := F.Are X → ∀ (B : board.Board) (i : Usize) (j : Fin N) root vote e (view : U64) z b,
  B.tables.val.length = B.views.val.length → B.rule = .Late → 0 < view.val → B.field i root vote e view = ok (some z) →
  z = (0 : Word) ∨ ∃ u, ∃ t ∈ tableAt B u, z = F.release root t.table.cx i.val ∧ 0 < u.val ∧
    (⟨j, kind vote, view.val - 1, b⟩ : Late.Vote N).Carries (u.val - 1)
omit F X k H in
/-- **The input of the committee's digest fixes what it names.** It is no input of the salt's hash, and neither is one of the other ten. -/
def Named : Prop := (∀ set c source (keys : List Bytes) set' c' source' (keys' : List Bytes), (∀ x ∈ source :: keys, x.length < 2 ^ 61) →
    (∀ x ∈ source' :: keys', x.length < 2 ^ 61) → strings "committee" (members set c source keys) =
      strings "committee" (members set' c' source' keys') → set = set' ∧ c = c' ∧ source = source' ∧ keys = keys') ∧
  (∀ e e' (seed seed' : Bytes), seed.length < 2 ^ 61 → seed'.length < 2 ^ 61 →
    strings "salt" [epochBytes e, seed] = strings "salt" [epochBytes e', seed'] → e = e' ∧ seed = seed') ∧
  ∀ f g (x : Input), strings "committee" f ≠ strings "salt" g ∧ strings "committee" f ≠ strings x.parts.1 x.parts.2 ∧
    strings "salt" g ≠ strings x.parts.1 x.parts.2
omit F X k H in
/-- **The hashes on a lasting secret** write zeros and give false if a secret input is zero, and else write the hash of their three fields.
They leave zeros in the caller's buffer of fresh bytes, under the model of zeroize, and copies, stack and heap are outside. Their
inputs fix these fields, and meet neither each other nor an input of the other twelve hashes. -/
def Mixes : Prop := (∀ (lasting fresh out : Word) key, Short key → board.hashed_root lasting key fresh out ⦃ b left r =>
      (∀ x ∈ left.val, x.val = 0) ∧ if lasting = 0 ∨ fresh = 0 then b = false ∧ r = (0 : Word)
      else b = true ∧ bytes r.val = read (stream "root" [bytes lasting.val, bytes key.val, bytes fresh.val]) 0 32 ⦄) ∧
  (∀ sender (lasting : Word) (fresh out : Long), Short sender → board.hedged sender lasting fresh out ⦃ b left r =>
      (∀ x ∈ left.val, x.val = 0) ∧ if lasting = 0 ∨ ∀ x ∈ fresh.val, x.val = 0 then b = false ∧ ∀ x ∈ r.val, x.val = 0
      else b = true ∧ bytes r.val = read (stream "hedge" [bytes sender.val, bytes lasting.val, bytes fresh.val]) 0 64 ⦄) ∧
  (∀ u (f g : List Bytes), (∀ x ∈ f, x.length < 2 ^ 61) → (∀ x ∈ g, x.length < 2 ^ 61) → strings u f = strings u g → f = g) ∧
  ∀ f g (x : Input), strings "root" f ≠ strings "hedge" g ∧ ∀ u ∈ ["root", "hedge"], strings u f ≠ strings "committee" g ∧
    strings u f ≠ strings "salt" g ∧ strings u f ≠ strings x.parts.1 x.parts.2
omit F X k H in
/-- **The crate's own hash functions** meet the premise Are, if the calls of ext.rs return. Votes and Honest also take Runs, which Joins
gives under Ends. -/
def Own : Prop := ∀ K k valid, OwnKeysHash.Kems K k valid → ∃ F : Funs, F.Are (OwnKeysHash.crate K) ∧ F.valid = valid ∧
  ∀ s, bytes (F.batch s).val = read (stream "batch" [s]) 0 64
end Refine.OwnKeys.Board
