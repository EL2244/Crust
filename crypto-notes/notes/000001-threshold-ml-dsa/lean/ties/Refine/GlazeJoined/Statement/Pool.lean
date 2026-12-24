import Refine.GlazeJoined.Statement.Program
/-! # A pool on bytes (section 6 of specs/glaze-joined.md)

A pool is a session of Refine.MoulinUnaided on an engine E and a program run: nonces, three rounds of the engine, the program, List, Toss, Link and
the final check. H stands for the hashes under the labels of this form, and O for those of the engine. A step has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Common Rust
open _root_.Moulin (Fp P)
open Refine.MoulinUnaided.Wire (Calls Chan Coins Coordinator Engine EngineStep Field Landed Next Party Prep Session Steps ascii begin
  commitments encode nonces opens packMod plain tossing' withFirst)
open _root_.Glaze.Game.Joined.OnEngine (Request)
open Refine.Glaze (F Four Hash stream digest drawF two eight four)
open Refine.Mldsa (read)

abbrev demand := MoulinUnaided.Wire.check

/-! ## The request -/
structure Ask where
  set : List ℕ
  (group sn : Bytes)
  (blocks per T : ℕ)
  L : Layout
  (secret chain far comb signers parties : ℕ)
  form : ℕ × ℕ
namespace Ask
variable (H : Hash) (a : Ask)
def quartets : ℕ := (a.blocks * a.per + 3) / 4
def model : Request := ⟨a.chain, a.quartets, a.far, a.comb ≠ 64⟩
/-- The request is not refused. -/
def Placed : Prop := 2 ≤ a.set.length ∧ a.set.length = a.signers ∧ a.blocks ≤ 2 ^ 16 ∧ a.per ≤ 2 ^ 10 ∧ 2 ≤ a.T ∧ a.T ≤ a.set.length ∧
  a.set.IsChain (· < ·) ∧ (∀ i ∈ a.set, i < 128 ∧ i < a.parties) ∧ a.model.Accepted ∧ (a.comb = 64 ∨ a.comb = 128)
def indices : List ℕ := a.set.map (· + 1)
def task : List Bytes := [ascii "glaze/jn", le 1 2, le 1 0, a.group, le 1 a.set.length ++ a.indices.flatMap (le 2),
  digest H "glaze-joined/pool-task" [[a.blocks, a.per, a.chain, a.comb].flatMap (le 4), eight a.far, a.sn]]
def seed : Bytes := digest H "glaze-joined/engine-crs" [a.group]
def channel (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan :=
  ⟨⟨false, a.indices, 0⟩, place, key, zeros 64, zeros 64, party, some (a.task H), 0, some (a.seed H)⟩
/-- The bytes of an entry at List, and of a listed entry at Link. -/
def entry : ℕ := a.L.block.hash * a.blocks + a.L.key.hash + 64
def tied : ℕ := 22 + a.L.keyProof
end Ask

/-! ## List, Toss and Link at a member -/
/-- A member: its key, the 64 bytes for List, and then its secret, the seed of its key block, its entry, the list with the digest after it,
and the pool as far as it is made. -/
structure Member where
  key : Key
  (coins secret keySeed entry list dg : Bytes)
  pool : Ready
abbrev Go := ExceptT Abort Option
variable (H : Hash) (a : Ask) (m : Member)
def tossCommit (sid : Bytes) (party : ℕ) (secret : Bytes) : Bytes := digest H "glaze-joined/toss-commit" [sid, two party, secret]
def keyBinding (toss : Bytes) (party : ℕ) (t : Four) : Bytes := digest H "glaze-joined/key-statement" [toss, two party, packF (List.ofFn t)]
namespace Member
def kappa : List ℤ := m.key.kappa.toList.take 128
def place : ℕ := a.set.idxOf m.key.id
def keyBlock : Block := ⟨context m.pool.sid m.key.id (2 ^ 32 - 1), m.keySeed, m.kappa, m.pool.nu⟩
/-- The shares plus the pad toward each higher number, and less the pad toward each lower one. -/
def padded (sid : Bytes) (e : List F) (mu : List Four) : Option (List F × List Four) := do
  let i := m.key.id
  let x ← (a.set.erase i).mapM fun j => (drawF (stream H "glaze-joined/pads" [m.key.pairs[j]!, sid, two (min i j), two (max i j)])
    (8 * a.quartets) 0).map fun y (n : ℕ) => if i < j then y.1.getD n 0 else -y.1.getD n 0
  pure (e.mapIdx fun k v => v + x.sum (8 * (k / 4) + k % 4), mu.mapIdx fun g v j => v j + x.sum (8 * g + 4 + j))
/-- The node, the cap and the digests of the leaves of block b. -/
def block (r : Ready) (b : ℕ) : Option (Bytes × Bytes × Bytes) := do
  let ctx := context r.sid r.party b; let x : Block := ⟨ctx, r.seeds[b]!, m.kappa, r.nu⟩; let n := a.L.block.hash
  let (d, cap) ← commitBlock H a.L x
  let held ← (List.range' (b * a.per) a.per).mapM fun k => (fixing H ctx r.seeds[b]! k).map (leafAt · r.e r.mu k)
  let l ← leaves H a.L x (b * a.per) held
  pure (blockNode H n ctx d (Glaze.root (levels (leafNode H n ctx) n l)), cap, l.flatten)
def listing (sid : Bytes) (e : List F) (mu : List Four) : Option Member := do
  let (e, mu) ← m.padded H a sid e mu
  let f := stream H "glaze-joined/list" [m.coins, sid, two m.key.id]
  let (nu, i) ← drawF f 4 (a.secret + 32)
  let r := { m.pool with sid, e, mu, nu := four nu, seeds := (List.range a.blocks).map fun b => read f (i + 32 * b) 32 }
  let (nodes, caps, leaves) := (← (List.range a.blocks).mapM (m.block H a r)).unzip.map id List.unzip
  let m := { m with secret := read f 0 a.secret, keySeed := read f a.secret 32, pool := { r with caps, leaves } }
  pure { m with entry := nodes.flatten ++ (← commitKey H a.L m.keyBlock) ++ tossCommit H sid m.key.id m.secret }
def toss (list dg : Bytes) : Except Abort Member := do
  demand .Form (list.length = a.set.length * a.entry)
  demand .OwnEntry ((cut a.entry a.set.length list)[m.place a]! = m.entry)
  pure { m with list, dg }
/-- Link: the columns, the shares of the links, and the tie with its proof. -/
def link (secrets : Bytes) : Go (Member × List F × Bytes) := do
  let r := m.pool; let n := a.set.length
  (demand .Form (secrets.length = n * a.secret) : Except _ _)
  (demand .Opening (∀ p < n, tossCommit H r.sid a.set[p]! (cut a.secret n secrets)[p]! = (cut a.entry n m.list)[p]!.drop (a.entry - 64)) : Except _ _)
  let seed := digest H "glaze-joined/toss" [a.group, a.sn, m.dg, secrets]
  let lam ← (lambda H seed : Option _)
  let own := r.mu.mapIdx fun g v j => v j + ∑ p ∈ Finset.range 4, lam[p]! j * r.e.getD (4 * g + p) 0
  let U ← (upsilon H seed m.key.id : Option _)
  let t := tie m.kappa r.nu U
  let .ok proof ← (proveKey H a.L m.keyBlock (keyBinding H seed m.key.id t) U : Option _) | throw .Draw
  pure ({ m with pool := { r with toss := seed, own, ties := r.ties.set (m.place a) t } }, lam.flatMap List.ofFn, packF (List.ofFn t) ++ proof)
/-- The tie in the entry x of the member at place p, if its proof holds for the digest that it listed. -/
def accepts (p : ℕ) (x : Bytes) : Option (Option Four) := (unpackF 4 (x.take 22)).elim (some none) fun t => do
  let r := m.pool; let j := a.set[p]!
  let d := ((cut a.entry a.set.length m.list)[p]!.drop (a.L.block.hash * a.blocks)).take a.L.key.hash
  let good ← verifyKey H a.L (context r.sid j (2 ^ 32 - 1)) d (keyBinding H r.toss j (four t)) (← upsilon H r.toss j) (four t) (x.drop 22)
  pure (if good then some (four t) else none)
/-- The reply to Link: the member keeps the links, and ties and nodes of those whose proofs it tests. -/
def settle (links : List F) (entries : Bytes) : Go Member := do
  let r := m.pool; let n := a.set.length; let places := verified (m.place a) n a.T
  (demand .Form (links.length = r.e.length ∧ entries.length = n * a.tied) : Except _ _)
  let x ← (places.mapM fun p => m.accepts H a p (cut a.tied n entries)[p]! : Option _)
  let some ties := x.mapM id | throw .Opening
  let nodes := (cut a.entry n m.list).mapIdx fun p y => if p = m.place a ∨ p ∈ places then y.take (a.L.block.hash * a.blocks) else []
  pure { m with pool := { r with nodes, ties := (places.zip ties).foldl (fun t y => t.set y.1 y.2) r.ties
                                 links := (List.range a.quartets).map fun g => four (links.drop (4 * g)) } }
end Member

/-! ## The session -/
inductive Phase (ω : Type)
  | nonces | upload | key | products | program (next : List Fp → Steps (Left ω)) | list (x : Left ω) | toss (x : Left ω)
  | link (w : List Fp → ω) | final (r : ℕ) (w : ω) | done (sid dg : Bytes)
structure Pooling (ε ω : Type) where (ask : Ask) (own : Option Member) (coins : Coins) (prep : Prep ε) (phase : Phase ω)
variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (run : Run ω)
def listed (n : ℕ) : Field := plain .listed [.bytes n] .signers .signers
namespace Pooling
variable (ch : Chan) (s : Pooling ε ω) (l : Landed)
def final (r : ℕ) (w : ω) : Except Abort (Next × Chan × Pooling ε ω) := do
  let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
  pure (.round round, ch, { s with prep := p, coins := c, phase := .final r w })
/-- The program's next round, or List. -/
def proceed : Steps (Left ω) → Go (Next × Chan × Pooling ε ω)
  | .round x next => pure (.round (Prep.opening O ch x), ch, { s with phase := .program next })
  | .done b => do
    let x ← (b : Except _ _)
    let own ← (s.own.mapM (·.listing H s.ask ch.sid x.e x.mu) : Option _)
    pure (.round (withFirst [listed s.ask.entry] (own.toList.map (·.entry))), ch, { s with own, phase := .list x })
def step : Go (Next × Chan × Pooling ε ω) :=
  let round (before : List Field) (e : EngineStep) (d : List Bytes) := Next.round (withFirst (before ++ E.fields e ch.parties.signers.length) d)
  let sure (x : Except Abort (Next × Chan × Pooling ε ω)) : Go _ := x
  match s.phase with
  | .nonces => sure do
    let (c, p, d) ← if ch.party then do
        let c ← s.coins.derive O ch.sid
        (c, ·) <$> s.prep.upload O E ch c 3
      else pure (s.coins, s.prep, [])
    pure (round [commitments 3 .signers .signers] .upload d, ch, { s with coins := c, prep := p, phase := .upload })
  | .upload => sure do
    let p := { s.prep with listed := some (l, 0) }
    let (p, d) ← if ch.party then p.key O E ch s.coins l 1 else pure (p, [])
    pure (round [tossing' 1 .signers .signers] .jointKey d, ch, { s with prep := p, phase := .key })
  | .key => sure do
    let (p, d) ← if ch.party then s.prep.multiply O E ch s.coins l else pure (s.prep, [])
    pure (round [] .multiply d, ch, { s with prep := p, phase := .products })
  | .products => do
    let p ← (s.prep.takeProducts E ch l 0 : Except _ _)
    let mine := if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none
    { s with prep := { p with products := [] } }.proceed H O ch (run mine (l.values P 0))
  | .program next => s.proceed H O ch (next (l.values P 0))
  | .list x => sure do
    let own ← s.own.mapM (·.toss s.ask (l.common.getD 0 []) ch.dg)
    pure (.round (withFirst [listed s.ask.secret] (own.toList.map (·.secret))), ch, { s with own, phase := .toss x })
  | .toss x => do
    let y ← s.own.mapM (·.link H s.ask (l.common.getD 0 []))
    let d := y.toList.flatMap fun y => [packMod (y.1.pool.own.flatMap List.ofFn), y.2.2]
    pure (.round (withFirst [.values (4 * s.ask.quartets), listed s.ask.tied] d), ch,
      { s with own := y.map (·.1), phase := .link (x.weighed (y.elim (.replicate 16 0) (·.2.1))) })
  | .link w => do
    let own ← s.own.mapM (·.settle H s.ask (l.values P 0) (l.common.getD 1 []))
    sure ({ s with own }.final O E ch l 0 (w (l.values P 0)))
  | .final r w => sure (if r = 4 then pure (.done, ch, { s with phase := .done ch.sid ch.dg }) else s.final O E ch l (r + 1) w)
  | .done .. => throw .OutOfTurn
end Pooling
/-- The session, where its steps end. A member ends with the ready pool, and the coordinator with name, last digest, set and blocks. -/
def pooling : Session (Pooling ε ω) Ready (Bytes × Bytes × List ℕ × ℕ) where
  step ch s l := (s.step H O E run ch l).run.getD (.error .Draw)
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := match s.phase, s.own with | .done _ dg, some m => .ok { m.pool with last := dg } | _, _ => .error .OutOfTurn
  atCoordinator s := match s.phase with | .done sid dg => .ok (sid, dg, s.ask.set, s.ask.blocks) | _ => .error .OutOfTurn
/-- The reply y is taken, and the step after it does not end. -/
def Stuck (st : Option (Party (Pooling ε ω))) (y : Bytes) : Prop :=
  ∃ p ∈ st, ∃ l ch, p.ch.receive O p.waiting y = .ok (l, ch) ∧ (p.state.step H O E run ch l).run = none
/-- A member starts on its key, the request that its caller approved, the task y, the count and 64 fresh bytes. ready says that the reference string
in hand serves the pool. -/
def Pooling.party (ready : Prop) (κ : Key) (y : Bytes) (count : ℕ) (fresh : Bytes) : Except Abort (Party (Pooling ε ω) × Bytes) := do
  demand .Task (κ.form.1 = 1 ∧ a.Placed ∧ y = encode (a.task H) ∧ κ.id ∈ a.set ∧ (∀ j ∈ a.set, j < κ.pairs.length) ∧ κ.group = a.group ∧
    κ.set = a.set ∧ le 1 κ.row = a.sn.take 1 ∧ κ.form = a.form ∧ Apart κ.pairs κ.set κ.id ∧ ready)
  demand .Draw (∃ x ∈ fresh, x ≠ 0)
  let f := stream H "glaze-joined/pool-coins" [hedge H κ 0 (y ++ eight count) fresh]
  let c : Coins := ⟨read f 0 64, read f 64 64, fun _ => none⟩
  let key (j : ℕ) := read (stream H "glaze-joined/engine-pair" [κ.pairs[a.set[j]!]!]) 0 32
  let empty : Ready := ⟨zeros 64, zeros 64, zeros 64, a.set, κ.id, a.group, a.sn, a.blocks, a.per, [], [], [], [], [], a.set.map 0, [], [], [], 0⟩
  begin O (a.channel H (a.set.idxOf κ.id) key true) ⟨a, some ⟨κ, read f 128 64, [], [], [], [], [], empty⟩, c, .start, .nonces⟩
    ⟨nonces .signers, [← c.nonce O (a.task H)]⟩
/-- The coordinator opens a pool, and gives the task. -/
def Pooling.coordinator : Except Abort (Coordinator (Pooling ε ω) × Bytes) := do
  demand .Task a.Placed
  pure (opens (a.channel H 0 (fun _ => []) false) ⟨a, none, .empty, .start, .nonces⟩ (nonces .signers), encode (a.task H))
end Refine.GlazeJoined.Pooled
