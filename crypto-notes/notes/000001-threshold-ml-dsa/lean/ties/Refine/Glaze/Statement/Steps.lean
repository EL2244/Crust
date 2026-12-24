import Refine.Glaze.Statement.Values
/-! # Glaze's steps at one party (section 9 of specs/glaze.md)

Each step takes the state and the bytes that arrive, and gives a reply or a refusal, and the next state. It has no value if
a call that it makes does not end. -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

/-! ## States -/

/-- A block that is bound to one content. Picks and scores are empty until Score. -/
structure Bound where
  (content mu sums : Bytes)
  cms : List Bytes
  picks : List (Option Pick)
  scores : List F
inductive Block
  | fresh
  | committed (drawn : List (Latent × Nonce)) (padSeed cm : Bytes)
  | bound (drawn : List (Latent × Nonce)) (bd : Bound)
  | proved (y : List R) (links : Four) (bd : Bound) (attempt : ℕ) (sent : List F)
  | used
instance : Inhabited Block := ⟨.used⟩
/-- The toss seed, lambda' and the opened links. -/
structure Toss where
  seed : Bytes
  lambda : Four
  links : List Four
/-- Where a pool stands from its start to its MAC check. In tossed, the links are the party's own shares. -/
inductive Link
  | started
  | echoed
  | tossed (t : Toss)
  | opened (t : Toss)
  | committed (t : Toss) (share : F3) (salt commit : Bytes)
  | settling (t : Toss) (commits : List Bytes)
  | ready
structure Pool where
  id : Bytes
  set : List ℕ
  (place blocks : ℕ)
  coins : List Coin
  fixed : List Fixed
  (seeds digests salts : List Bytes)
  tree : List (List Bytes)
  (tossSecret tossCommit checkSecret checkCommit : Bytes)
  (roots tossCommits checkCommits : List Bytes)
  link : Link
  /-- Set once the MAC check has passed. -/
  toss : Option Toss
  state : List Block
structure Signer where
  coins : Option Coins
  pool : Option Pool
  /-- The id of the last pool started. -/
  last : Option Bytes

/-- A computation that may refuse, or may not end. -/
abbrev Run := ExceptT Abort Option
/-- A step: its reply or refusal, and the state after it. -/
abbrev Step (σ α : Type) := Option (Except Abort α × σ)
def need (p : Prop) (e : Abort) : Except Abort Unit := if p then .ok () else .error e
def orElse {α : Type} (x : Option α) (e : Abort) : Except Abort α := x.elim (.error e) .ok
/-- A step whose refusal leaves the state s. -/
def Run.keep {σ α : Type} (s : σ) (x : Run (α × σ)) : Step σ α :=
  x.run.map fun | .ok (r, s') => (.ok r, s') | .error e => (.error e, s)
/-- A call that may not end, and whose inner none is the refusal e. -/
def Run.call {α : Type} (x : Option (Option α)) (e : Abort) : Run α := ExceptT.mk (x.map (orElse · e))

variable (O : Outside) (Γ : Setting) (κ : Key)

/-! ## The pool -/

def Key.before (f : Fixed) (c : Coin) : Before := ⟨f.a, κ.kappa.toList.take 128, f.j, f.j', c.e, List.ofFn c.mu⟩

/-- Pool1, steps 1 and 2, on one stream: the fixed values, then a seed for each block, a salt for each leaf, and the two
secrets. -/
def Pool.make (id : Bytes) (set : List ℕ) (place blocks : ℕ) (coins : List Coin) (seed : Bytes) : Run Pool := do
  let f := stream O.H "glaze/pool" [seed, id, two κ.id]
  let (fixed, i) ← (draws (O.fix f) coins.length 0 : Option _)
  let seeds := (List.range blocks).map fun b => read f (i + 32 * b) 32
  let digests ← (List.range blocks).mapM fun b =>
    Run.call (O.blockCommit (context id κ.id b) seeds[b]! (κ.kappa.toList.take 128)) .nobody
  let i := i + 32 * blocks
  let salts := (List.range coins.length).map fun k => read f (i + Γ.salt * k) Γ.salt
  let leaves ← (List.range coins.length).mapM fun k => do
    let b := k / Γ.perBlock
    let values ← Run.call (O.leaf (context id κ.id b) seeds[b]! (κ.before fixed[k]! coins[k]!)) .nobody
    pure (O.leafDigest (context id κ.id b) (k % Γ.perBlock) values salts[k]!)
  let i := i + Γ.salt * coins.length
  let (tossSecret, checkSecret) := (read f i 32, read f (i + 32) 32)
  pure { id, set, place, blocks, coins, fixed, seeds, digests, salts, tree := levels O.H (digests ++ leaves)
         tossSecret, tossCommit := digest O.H "glaze/toss-commit" [id, two κ.id, tossSecret]
         checkSecret, checkCommit := digest O.H "glaze/check-toss-commit" [id, two κ.id, checkSecret]
         roots := [], tossCommits := [], checkCommits := [], link := .started, toss := none
         state := .replicate blocks .fresh }

/-- A set as an integer, with bit i for party i below 32. Numbers are read modulo 2^32. -/
def setMask (set : List ℕ) : ℕ := set.foldl (fun m i => if i % 2 ^ 32 < 32 then m ||| 2 ^ (i % 2 ^ 32) else m) 0
/-- (B6): the key's list names the row and the set (an empty list of sets names each set of the row's size), or the key has no list and the row no number. -/
def Key.Serves : Prop := match κ.list with
  | some (rows, sets) => Γ.number ∈ rows ∧ κ.set.length = Γ.signers ∧ (sets = [] ∨ setMask κ.set ∈ sets)
  | none => Γ.number = 0
/-- The key names the group's public key and carries the numbers and lengths of the group's row, share and rest have one scale between 0 and q, Key.Serves
holds, and the group has a name just if the row is centred. -/
def Key.Fits : Prop :=
  κ.group = digest O.H "glaze/pool-group" [Γ.pk] ∧ κ.variances = Γ.variances ∧ κ.bound = (Γ.m0, Γ.b) ∧ κ.l = Γ.l ∧
  κ.polys = Γ.l + Γ.k ∧ κ.share.length = Γ.l + Γ.k ∧ κ.pairs.length = Γ.n ∧ κ.scale = κ.restScale ∧
  0 < κ.scale ∧ κ.scale < q ∧ κ.Serves Γ ∧ κ.row = Γ.number ∧ Γ.tag.isSome = Γ.centred ∧ κ.wide = Γ.wide
/-- The key has the scale of the group's T and N, and the mark apart, which keyOf (Statement/Calls) computes from its pair keys. -/
def Key.Sound : Prop := κ.scale = Γ.scale ∧ κ.apart = true

/-- (V1) but for the test of the own key (Statement/Public), the tests of the share, which the public Pool1 makes (Tied in Statement/Public), and the refusal of a fifth digit (the prover's, in Pool.make): the pool id, the set, the count of
blocks and the coins that the party holds. -/
def admit (s : Signer) (msg : Bytes) : Except Abort (Bytes × List ℕ × ℕ × List Coin) := do
  let (id, set, blocks) ← Parse.all (do
    let id ← Parse.take 32
    let t ← Parse.num 2
    guard (t = Γ.signers)
    let set ← Parse.many 2 t
    pure (id, set.map number, ← Parse.num 2)) msg
  need (set.Pairwise (· < ·) ∧ ∀ j ∈ set, j < Γ.n) .malformed
  need (set = κ.set) .coordinator
  need (κ.Fits O Γ) .key
  need (κ.Sound Γ) .key
  need (κ.id ∈ set) .coordinator
  let held ← orElse s.coins .coordinator
  need (held.party = κ.id ∧ held.group = κ.group ∧ held.chain = Γ.chain ∧ held.far = Γ.far ∧ held.tag = Γ.tag) .key
  need (held.pool = id ∧ held.set = set ∧ held.shares.length = blocks * Γ.perBlock ∧ blocks * Γ.perBlock ≠ 0 ∧
    s.last ≠ some id) .coordinator
  pure (id, set, blocks, held.shares)

/-- Pool1. Once admit has passed, the coins are used up, also if the prover then refuses a block or a leaf. -/
def Signer.start (s : Signer) (msg seed : Bytes) : Step Signer Bytes :=
  match admit O Γ κ s msg with
  | .error e => some (.error e, s)
  | .ok (id, set, blocks, coins) => Run.keep { s with coins := none } do
    let p ← Pool.make O Γ κ id set (set.idxOf κ.id) blocks coins seed
    pure (root p.tree ++ p.tossCommit ++ p.checkCommit, ⟨none, some p, some id⟩)

namespace Pool
variable (p : Pool)

/-- Each value made opens the commitment at its place. The first miss names its member, or the coordinator if it is the
party's own. -/
def opens (made commits : List Bytes) : Except Abort Unit :=
  match (List.range p.set.length).find? fun i => made[i]! ≠ commits[i]! with
  | none => .ok ()
  | some i => .error (if i = p.place then .coordinator else .party p.set[i]!)

/-- Pool2. -/
def echo (msg : Bytes) : Except Abort (Bytes × Pool) := do
  let .started := p.link | throw .coordinator
  let all ← (Parse.many 64 (3 * p.set.length)).all msg
  let part (j : ℕ) := (List.range p.set.length).map fun i => all[3 * i + j]!
  need ((part 0)[p.place]! = root p.tree ∧ (part 1)[p.place]! = p.tossCommit ∧ (part 2)[p.place]! = p.checkCommit) .coordinator
  pure (p.tossSecret, { p with roots := part 0, tossCommits := part 1, checkCommits := part 2, link := .echoed })

/-- Every member's secret, tested against its commitment under the label l. -/
def secrets (l : String) (commits : List Bytes) (msg : Bytes) : Except Abort (List Bytes) := do
  let x ← (Parse.many 32 p.set.length).all msg
  p.opens ((List.range p.set.length).map fun i => digest O.H l [p.id, two p.set[i]!, x[i]!]) commits
  pure x

/-- Pool3. -/
def tossed (msg : Bytes) : Run (Bytes × Pool) := do
  let .echoed := p.link | throw .coordinator
  let x ← (p.secrets O "glaze/toss-commit" p.tossCommits msg : Except _ _)
  let seed := digest O.H "glaze/toss" (Γ.tr :: Γ.tag.toList ++ [p.id] ++ (List.range p.set.length).flatMap fun i =>
    [two p.set[i]!, p.roots[i]!, p.tossCommits[i]!, x[i]!])
  let lambda ← (linkChallenge O.H seed : Option _)
  let sent := p.coins.map (·.link lambda)
  pure (putFours sent, { p with link := .tossed ⟨seed, lambda, sent⟩ })

/-- Pool4. -/
def openLinks (msg : Bytes) : Except Abort (Bytes × Pool) := do
  let .tossed t := p.link | throw .coordinator
  let all ← (Parse.elements (4 * t.links.length)).all msg
  let links := (List.range t.links.length).map fun k => four (all.drop (4 * k))
  pure (p.checkSecret, { p with link := .opened { t with links } })

/-- Pool5. -/
def check (msg seed : Bytes) : Run (Bytes × Pool) := do
  let .opened t := p.link | throw .coordinator
  let x ← (p.secrets O "glaze/check-toss-commit" p.checkCommits msg : Except _ _)
  let checkSeed := digest O.H "glaze/check" ([p.id, t.seed] ++ (List.range p.set.length).flatMap fun i =>
    [two p.set[i]!, p.checkCommits[i]!, x[i]!])
  let rho ← (coefficients O.H checkSeed t.links.length : Option _)
  let view := digest O.H "glaze/check-view" [t.seed, checkSeed, putFours t.links]
  let pad ← (checkPad O.H κ.pairs κ.id p.set p.id view : Option _)
  let share := checkShare p.coins t.lambda t.links rho + pad
  let salt := read (stream O.H "glaze/check-salt" [seed, p.id, two κ.id]) 0 32
  let commit := Glaze.checkCommit O.H p.id κ.id share salt
  pure (commit, { p with link := .committed t share salt commit })

/-- Pool6. -/
def settle (msg : Bytes) : Except Abort (Bytes × Pool) := do
  let .committed t share salt commit := p.link | throw .coordinator
  let commits ← (Parse.many 64 p.set.length).all msg
  need (commits[p.place]! = commit) .coordinator
  pure (putF3 share ++ salt, { p with link := .settling t commits })

/-- Pool7, up to its last test: the toss, and the sum of the opened check shares. -/
def opened (msg : Bytes) : Except Abort (Toss × F3) := do
  let .settling t commits := p.link | throw .coordinator
  let all ← (Parse.many 50 p.set.length).all msg
  let x ← all.mapM (Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32))
  p.opens ((List.range p.set.length).map fun i => Glaze.checkCommit O.H p.id p.set[i]! x[i]!.1 x[i]!.2) commits
  pure (t, (x.map (·.1)).sum)

/-! ## A block -/

/-- The values that a block fixed before the toss are overwritten. -/
def wipe (b : ℕ) : Pool :=
  let inside (k : ℕ) := b * Γ.perBlock ≤ k ∧ k < (b + 1) * Γ.perBlock
  { p with fixed := p.fixed.mapIdx fun k x => if inside k then default else x
           coins := p.coins.mapIdx fun k x => if inside k then default else x
           salts := p.salts.mapIdx fun k x => if inside k then [] else x
           seeds := p.seeds.set b (.replicate 32 0) }
def put (b : ℕ) (x : Block) : Pool := { p with state := p.state.set b x }
/-- The request names this pool and one of its blocks. -/
def names (id : Bytes) (b : ℕ) : Except Abort Unit := need (id = p.id ∧ b < p.blocks) .coordinator

def retire (b : ℕ) : Except Abort (Unit × Pool) := do
  need (b < p.blocks ∧ p.toss.isSome) .coordinator
  pure ((), (p.put b .used).wipe Γ b)

/-- The latent and the nonce of attempt k of the pool, from place i of the stream f. -/
def attempt (seed : Bytes) (f : Flow) (k i : ℕ) : Option ((Latent × Nonce) × ℕ) := do
  let rot ← O.expand seed κ.id k
  let (lat, i) ← O.latent p.fixed[k]! (shifts O.H seed κ.id k) rot f i
  let (nonce, i) ← O.nonce (lat.g.take 256) f i
  pure ((lat, nonce), i)

/-- Commit. -/
def commit (msg seed : Bytes) : Run (Bytes × Pool) := do
  let (id, b) ← (Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) msg : Except _ _)
  (p.names id b : Except _ _)
  let .fresh := p.state[b]! | throw .coordinator
  let t ← (orElse p.toss .coordinator : Except _ _)
  let f := stream O.H "glaze/commit" [seed, id, two κ.id, two b]
  let padSeed := read f 0 32
  let cm := padCommit O.H id κ.id b padSeed
  let (drawn, _) ← ((List.range Γ.perBlock).foldlM (fun (drawn, i) k =>
    (p.attempt O κ t.seed f (b * Γ.perBlock + k) i).map fun (x, i) => (drawn ++ [x], i)) ([], 32) : Option _)
  let padded (k : ℕ) := pack Γ.bits <|
    List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) drawn[k]!.2.cells (cellPad O.H id κ.id b padSeed k Γ.cells Γ.bits)
  pure (cm ++ (List.range Γ.perBlock).flatMap padded, p.put b (.committed drawn padSeed cm))

/-- Reveal, on the approved message. -/
def reveal (msg approved : Bytes) : Except Abort (Bytes × Pool) := do
  let (id, b, M, cms, sums) ← Parse.all (do
    pure (← Parse.take 32, ← Parse.num 2, ← Parse.string, ← Parse.many 64 p.set.length,
      ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8)))) msg
  p.names id b
  need (M = approved) .coordinator
  let t ← orElse p.toss .coordinator
  let .committed drawn padSeed cm := p.state[b]! | throw .coordinator
  need (cms[p.place]! = cm) .coordinator
  let mu := read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64
  let content := digest O.H "glaze/content" ([id, t.seed, two b] ++ p.set.map two ++ [mu] ++ cms ++ [sums])
  pure (padSeed, p.put b (.bound drawn ⟨content, mu, sums, cms, [], []⟩))

/-- The sent score of an attempt with the challenge c: the share e of E plus the dithered score on kappa c. -/
def sentScore (c : R) (lat : Latent) (e : F) (f : Flow) (i : ℕ) : Run (F × ℕ) := do
  let kc := intProduct κ.kappa c
  (need ((kc.toList.map (· ^ 2)).sum ≤ Γ.b ^ 2) .nobody : Except _ _)
  let (units, i) ← (O.dithered (O.padded kc lat) f i : Option _)
  pure (e + units, i)

/-- Score. -/
def score (msg seed : Bytes) : Run (Bytes × Pool) := do
  let (id, b, seeds) ← (Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.many 32 p.set.length)) msg : Except _ _)
  (p.names id b : Except _ _)
  let .bound drawn bd := p.state[b]! | throw .coordinator
  (need (bd.picks = []) .coordinator : Except _ _)
  (p.opens ((List.range p.set.length).map fun l => padCommit O.H id p.set[l]! b seeds[l]!) bd.cms : Except _ _)
  let cells ← (orElse (openSums O.H Γ id p.set b bd.sums seeds) .malformed : Except _ _)
  let picks := cells.map fun x => O.steer bd.mu x p.set.length
  let f := stream O.H "glaze/score" [seed, id, two κ.id, two b]
  let (scores, _) ← (List.range Γ.perBlock).foldlM (fun (scores, i) k =>
    match picks[k]! with
    | none => pure (scores ++ [0], i)
    | some pick => do
      let (o, i) ← sentScore O Γ κ pick.c drawn[k]!.1 p.coins[b * Γ.perBlock + k]!.e f i
      pure (scores ++ [o], i)) ([], 0)
  pure (putF scores, p.put b (.bound drawn { bd with picks, scores }))

/-- The statement of a member's proof for attempt k of block b. -/
def statement (t : Toss) (party b k : ℕ) (c : R) (content : Bytes) (sent : F) (links : Four) (block : Bytes)
    (values : List F) : Option Input := do
  let gk := b * Γ.perBlock + k
  let rotation ← O.expand t.seed party gk >>= O.rounded
  let s := shifts O.H t.seed party gk
  pure { party := two party, content, attempt := gk, challenge := c.toList, rotation, shifts := [s.1, s.2], low := Γ.low
         high := Γ.high, lambda := List.ofFn t.lambda, sent, links := List.ofFn links, b := Γ.b.toNat, halfB2 := Γ.halfB2
         m0 := Γ.m0.toNat, context := context p.id party b, block, opened := values }
/-- The first field of a view: the content, or on a centred row a digest of the content and the kept challenge. -/
def head (content : Bytes) (pick : Pick) : Bytes :=
  if Γ.tag = none then content else digest O.H "glaze/pick-view" [content, pick.ct.take Γ.hash]
/-- The first 72 bytes of a reply to Prove. -/
def view (content : Bytes) (k : ℕ) (sent : F) : Bytes := content ++ two k ++ putF [sent]

/-- (V11), (V12) and step 11: the reply to Prove, and the share of the link in it. -/
def openLeaf (b k : ℕ) (rho : ℤ) (bd : Bound) (sent : List F) (seed : Bytes) : Run (Bytes × Four) := do
  let pick ← (orElse bd.picks[k]! .coordinator : Except _ _)
  (need (sent[p.place]! = bd.scores[k]! ∧ InWindow Γ sent) .coordinator : Except _ _)
  let gk := b * Γ.perBlock + k
  let t ← (orElse p.toss .coordinator : Except _ _)
  let pre := κ.before p.fixed[gk]! p.coins[gk]!
  let values ← Run.call (O.leaf (context p.id κ.id b) p.seeds[b]! pre) .nobody
  let links := p.coins[gk]!.link t.lambda
  let st ← (p.statement O Γ t κ.id b k pick.c bd.content bd.scores[k]! links p.digests[b]! values : Option _)
  let proof ← Run.call (O.prove st pre (((rho + 2 ^ 53) / 2 ^ 54) % 2 ^ 32).toNat p.seeds[b]! seed) .nobody
  pure (view (head O Γ bd.content pick) k bd.scores[k]! ++ putF (List.ofFn links) ++ putF values ++ p.salts[gk]! ++
    (path p.tree (p.blocks + gk)).flatten ++ p.digests[b]! ++ (path p.tree b).flatten ++ le 4 proof.length ++ proof, links)

/-- (V10): the block, the attempt, the sent scores, and what the scored block holds. -/
def called (msg : Bytes) : Except Abort (ℕ × ℕ × List F × List (Latent × Nonce) × Bound) := do
  let (id, b, k, sent) ← Parse.all (do
    pure (← Parse.take 32, ← Parse.num 2, ← Parse.num 2, ← Parse.elements p.set.length)) msg
  p.names id b
  need (k < Γ.perBlock) .coordinator
  let .bound drawn bd := p.state[b]! | throw .coordinator
  need (bd.picks ≠ []) .coordinator
  pure (b, k, sent, drawn, bd)

/-- Prove. Once (V10) has passed, the block is wiped whatever follows, and it is used unless step 11 makes it proved. -/
def prove (msg seed : Bytes) : Step Pool Bytes :=
  match p.called Γ msg with
  | .error e => some (.error e, p)
  | .ok (b, k, sent, drawn, bd) => Run.keep ((p.put b .used).wipe Γ b) do
    let (out, links) ← p.openLeaf O Γ κ b k drawn[k]!.1.rho bd sent seed
    pure (out, (p.wipe Γ b).put b (.proved drawn[k]!.2.y links bd k sent))

/-- A reply to Prove, as the others read it. -/
structure Proved where
  links : Four
  values : List F
  salt : Bytes
  path : List Bytes
  block : Bytes
  blockPath : List Bytes
  proof : Bytes
def readProved (d : ℕ) : Parse Proved := do
  let _ ← Parse.take 72
  pure ⟨four (← Parse.elements 4), ← Parse.elements 1035, ← Parse.take Γ.salt, ← Parse.many 64 d, ← Parse.take 64,
    ← Parse.many 64 d, ← Parse.string⟩

/-- (V13') to (V15) on the reply of the member at place l, which gives its share of the link. -/
def checkReply (t : Toss) (b k : ℕ) (content : Bytes) (pick : Pick) (l : ℕ) (sent : F) (reply : Bytes) : Run Four := do
  let party := p.set[l]!
  (need (72 ≤ reply.length ∧ reply.take 72 = view (head O Γ content pick) k sent) .nobody : Except _ _)
  let r ← (orElse ((readProved Γ (depth (p.blocks + p.blocks * Γ.perBlock))).all reply).toOption (.party party) : Except _ _)
  let leaf := O.leafDigest (context p.id party b) k r.values r.salt
  (need (Leads O.H p.roots[l]! leaf (p.blocks + b * Γ.perBlock + k) r.path) (.party party) : Except _ _)
  (need (Leads O.H p.roots[l]! r.block b r.blockPath) (.party party) : Except _ _)
  let st ← (p.statement O Γ t party b k pick.c content sent r.links r.block r.values : Option _)
  let accepted ← (O.verify st r.proof : Option _)
  (need accepted (.party party) : Except _ _)
  pure r.links

/-- The sum of the party's masks on coefficient x: added toward a higher number, taken away toward a lower one. -/
def masks (content : Bytes) (k x : ℕ) : Fq :=
  (p.set.map fun j => if κ.id < j then mask O.H κ.pairs[j]! content k x
    else if j < κ.id then -mask O.H κ.pairs[j]! content k x else 0).sum
/-- The response before its masks, y + c share / scale. -/
def bare (c : R) (y : List R) (x : ℕ) : Fq :=
  (((y[x / 256]!)[x % 256]! : ℤ) : Fq) + (((intProduct κ.share[x / 256]! c)[x % 256]! : ℤ) : Fq) * (κ.scale : Fq)⁻¹
/-- Step 12. -/
def respond (content : Bytes) (k : ℕ) (c : R) (y : List R) : Bytes :=
  pack 23 ((List.range (Γ.l * 256)).map fun x => (bare κ c y x + p.masks O κ content k x).val)

/-- The replies of the other members, each after its length. The own place holds nothing. -/
def replies : Parse (List Bytes) := (List.range p.set.length).mapM fun l => if l = p.place then pure [] else Parse.string

/-- (V13') to (V16) and step 12, on the request past its first 34 bytes. -/
def release (b k : ℕ) (y : List R) (links : Four) (bd : Bound) (sent : List F) (rest : Bytes) : Run Bytes := do
  let rs ← (p.replies.all rest : Except _ _)
  let gk := b * Γ.perBlock + k
  let t ← (orElse p.toss .coordinator : Except _ _)
  let pick ← (orElse bd.picks[k]! .coordinator : Except _ _)
  let sum ← (List.range p.set.length).foldlM (fun sum l =>
    if l = p.place then pure sum else (sum + ·) <$> p.checkReply O Γ t b k bd.content pick l sent[l]! rs[l]!) links
  (need (sum = t.links[gk]!) .nobody : Except _ _)
  pure (p.respond O Γ κ bd.content gk pick.c y)

/-- Answer. Once (V13) has passed, the block is used, whatever follows. -/
def answer (msg : Bytes) : Step Pool Bytes :=
  if msg.length < 34 then some (.error .malformed, p) else
  let b := number ((msg.drop 32).take 2)
  if msg.take 32 = p.id ∧ b < p.blocks then
    match p.state[b]! with
    | .proved y links bd k sent => (p.release O Γ κ b k y links bd sent (msg.drop 34)).run.map (·, p.put b .used)
    | _ => some (.error .coordinator, p)
  else some (.error .coordinator, p)
end Pool

/-! ## The calls of a signer -/

/-- What a caller may ask of a signer. Seeds are the fresh bytes of the call. -/
inductive Call
  | takeCoins (c : Coins)
  | retire (b : ℕ)
  | start (msg seed : Bytes)
  | echo (msg : Bytes)
  | toss (msg : Bytes)
  | link (msg : Bytes)
  | check (msg seed : Bytes)
  | settle (msg : Bytes)
  | ready (msg : Bytes)
  | commit (msg seed : Bytes)
  | reveal (msg approved : Bytes)
  | score (msg seed : Bytes)
  | prove (msg seed : Bytes)
  | answer (msg : Bytes)

/-- A step of the pool, if the signer has one. -/
def Signer.onPool (s : Signer) (f : Pool → Step Pool Bytes) : Step Signer Bytes :=
  match s.pool with
  | none => some (.error .coordinator, s)
  | some p => (f p).map fun (r, p') => (r, { s with pool := some p' })
/-- Pool7: the pool is ready if the shares sum to zero, and ends if not. -/
def Signer.ready (s : Signer) (msg : Bytes) : Except Abort Bytes × Signer :=
  match s.pool with
  | none => (.error .coordinator, s)
  | some p => match p.opened O msg with
    | .error e => (.error e, s)
    | .ok (t, sum) =>
      if sum = 0 then (.ok [], { s with pool := some { p with link := .ready, toss := some t } })
      else (.error .nobody, { s with pool := none })

/-- One call. A call with no reply gives the empty string. -/
def Signer.step (s : Signer) : Call → Step Signer Bytes
  | .takeCoins c => some (.ok [], { s with coins := some c })
  | .retire b => s.onPool fun p => Run.keep p (((fun x => ([], x.2)) <$> p.retire Γ b : Except _ _))
  | .start msg seed => s.start O Γ κ msg seed
  | .echo msg => s.onPool fun p => Run.keep p (p.echo msg : Except _ _)
  | .toss msg => s.onPool fun p => Run.keep p (p.tossed O Γ msg)
  | .link msg => s.onPool fun p => Run.keep p (p.openLinks msg : Except _ _)
  | .check msg seed => s.onPool fun p => Run.keep p (p.check O κ msg seed)
  | .settle msg => s.onPool fun p => Run.keep p (p.settle msg : Except _ _)
  | .ready msg => some (s.ready O msg)
  | .commit msg seed => s.onPool fun p => Run.keep p (p.commit O Γ κ msg seed)
  | .reveal msg approved => s.onPool fun p => Run.keep p (p.reveal O Γ msg approved : Except _ _)
  | .score msg seed => s.onPool fun p => Run.keep p (p.score O Γ κ msg seed)
  | .prove msg seed => s.onPool fun p => p.prove O Γ κ msg seed
  | .answer msg => s.onPool fun p => p.answer O Γ κ msg

end Refine.Glaze
