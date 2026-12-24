import Refine.GlazeJoined.Statement.Steer
import Refine.Glaze.Statement.Parts.Latent
import Refine.Glaze.Statement.Parts.Score
/-! # The steps of a signer and of the coordinator (section 7 of specs/glaze-joined.md), in the plain kind

A step takes the state and the bytes that arrive, and gives a reply or a refusal, and the next state. It has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeJoined
open Rust Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (read intProduct)
open Glaze (F Four Hash Flow Fixed Latent Nonce Parse stream digest two eight pack unpack four rounded roundedUp sq depth)
open Glaze.Steering (File challenge Admits)

inductive Abort | malformed | coordinator | proof | nobody | key | bytes | gates
/-- What the steps read of a group: the sizes, the bytes of a secret, the numbers, the names and the rule of steering. -/
structure Setting where
  (number T signers n l per secret : ℕ)
  form : ℕ × ℕ
  L : Layout
  row : Numbers
  (level scale inverse lift halfT : ℤ)
  (tr group sn record : Bytes)
  S : Glaze.Steering.Key
  file : File
/-- A key, with the sampler of nonces that its rest gives. -/
structure Key where
  (id row : ℕ)
  form : ℕ × ℕ
  share : List R
  scale : ℤ
  kappa : R
  bound : ℤ × ℤ
  pairs : List Bytes
  set : List ℕ
  group : Bytes
  nonce : List ℤ → Flow → ℕ → Option (Nonce × ℕ)
/-- A ready pool. Nodes and ties stand by place, and seeds, caps and the digests of leaves by block. -/
structure Ready where
  (sid last toss : Bytes)
  set : List ℕ
  party : ℕ
  (group sn : Bytes)
  (blocks per : ℕ)
  e : List F
  (mu own links : List Four)
  nodes : List Bytes
  ties : List Four
  (seeds caps leaves : List Bytes)
  nu : Four
structure Drawn where
  y : List R
  latent : Latent
  radius : ℤ
  fixed : Fixed
structure Bound where (digest content mu : Bytes)
structure Scored where
  cts : List Bytes
  live : List Bool
  scores : List F
structure Called where
  y : List R
  content : Bytes
  attempt : ℕ
  ct : Bytes
  scores : List F
  seeds : Bytes
inductive Phase
  | fresh | committed (drawn : List Drawn) (seed : Bytes) | bound (drawn : List Drawn) (seed : Bytes) (bd : Bound)
  | scored (drawn : List Drawn) (seed : Bytes) (bd : Bound) (sc : Scored) | proved (c : Called) | spent
structure Pool where
  ready : Ready
  place : ℕ
  state : List Phase
structure Signer where
  pool : Option Pool
  last : Option Bytes
instance : Inhabited Phase := ⟨.spent⟩
instance : Inhabited Drawn := ⟨⟨[], default, 0, default⟩⟩

abbrev Run := ExceptT Abort Option
abbrev Step (σ : Type) := Option (Except Abort Bytes × σ)
def need (p : Prop) (e : Abort) : Except Abort Unit := if p then .ok () else .error e
def orElse {α : Type} (x : Option α) (e : Abort) : Except Abort α := x.elim (.error e) .ok
/-- After the tests x, whose refusal leaves the state s, the step goes on as f says. -/
def after {σ α : Type} (s : σ) (x : Except Abort α) (f : α → Step σ) : Step σ := match x with | .ok a => f a | .error e => some (.error e, s)
/-- A step whose refusal leaves the state s. -/
def keep {σ : Type} (s : σ) (x : Run (Bytes × σ)) : Step σ := x.run.map fun | .ok (r, s') => (.ok r, s') | .error e => (.error e, s)

variable (H : Hash) (Γ : Setting) (κ : Key)
/-- The cells of an attempt, their bytes, and the bytes of a commitment hash. -/
def Setting.cells : ℕ := Γ.S.P.k * 256
def Setting.cb : ℕ := Γ.S.P.k * 352
def Setting.hb : ℕ := Γ.S.P.lambda / 4
def Setting.mu (M : Bytes) : Bytes := read (Fips204.real.H (Γ.tr ++ [0, 0] ++ M)) 0 64
/-- The sum of the scores lies in the window, as an integer in [0, P). -/
def InWindow (x : List F) : Prop := Γ.level ≤ x.sum.val ∧ (x.sum.val : ℤ) < Γ.level + window
def hedge (step : ℕ) (request fresh : Bytes) : Bytes :=
  digest H "glaze-joined/hedge" [κ.pairs[κ.id]!, κ.group, two κ.id, le 1 step, request, fresh]
def Key.Serves : Prop := κ.group = Γ.group ∧ κ.form = Γ.form ∧ κ.row = Γ.number ∧ κ.bound = (Γ.row.m0, Γ.row.b) ∧
  κ.set.length = Γ.signers ∧ κ.pairs.length = Γ.n ∧ κ.scale = Γ.scale
/-- The direction and the indices of attempt a, and what its leaf holds. -/
def fixing (ctx seed : Bytes) (a : ℕ) : Option Fixed := (Glaze.Sample.fix (stream H "glaze-joined/fix" [ctx, seed, eight a]) 0).map (·.1)
def leafAt (x : Fixed) (e : List F) (mu : List Four) (a : ℕ) : Leaf := ⟨x.a, (x.j, x.j'), four (e.drop (4 * (a / 4))), mu[a / 4]!⟩

namespace Pool
variable (p : Pool)
def put (b : ℕ) (x : Phase) : Pool := { p with state := p.state.set b x }
def Closed (b : ℕ) : Prop := match p.state[b]! with | .proved _ | .spent => True | _ => False
/-- The seed and the cap of block b go, and the shares of its quartets that no open block reads. -/
def wipe (b : ℕ) : Pool :=
  let gone (g : ℕ) := b * Γ.per / 4 ≤ g ∧ g < ((b + 1) * Γ.per + 3) / 4 ∧ ∀ o, 4 * g / Γ.per ≤ o → o ≤ (4 * g + 3) / Γ.per → p.Closed o
  { p with ready := { p.ready with
      seeds := p.ready.seeds.set b (zeros 32), caps := p.ready.caps.set b []
      e := p.ready.e.mapIdx fun i x => if gone (i / 4) then 0 else x, mu := p.ready.mu.mapIdx fun g x => if gone g then 0 else x } }
def spend (b : ℕ) : Pool := (p.put b .spent).wipe Γ b
/-- The block that the head names. -/
def block (msg : Bytes) : Except Abort ℕ := do
  need (12 ≤ msg.length) .malformed
  let b := number ((msg.drop 8).take 4)
  need (msg.take 8 = p.ready.sid.take 8 ∧ b < p.state.length) .coordinator
  pure b
/-- The same for a call with fresh bytes, which must not all be zero. -/
def blockOn (msg fresh : Bytes) : Except Abort ℕ := do need (∃ x ∈ fresh, x ≠ 0) .bytes; p.block msg
def ctx (party b : ℕ) : Bytes := context p.ready.sid party b
/-- The bytes of a call. -/
def bytesOf (step b : ℕ) (msg fresh : Bytes) : Bytes := (hedge H κ step (p.ctx κ.id b ++ msg) fresh).take Γ.secret

def commit (msg fresh : Bytes) : Step Pool := keep p do
  let b ← (p.blockOn msg fresh : Except _ _)
  (need (msg.length = 12) .malformed : Except _ _)
  let .fresh := p.state[b]! | throw .coordinator
  let ctx := p.ctx κ.id b; let r := p.ready
  let f := stream H "glaze-joined/commit" [ctx, p.bytesOf H Γ κ 2 b msg fresh]
  let seed := read f 0 Γ.secret
  let turn ← (turning H r.toss κ.id b : Option _)
  let (drawn, _) ← ((List.range Γ.per).foldlM (fun (drawn, i) k => do
    let x ← fixing H ctx r.seeds[b]! (b * Γ.per + k)
    let (lat, i) := Glaze.Sample.latent x (shifts H r.toss κ.id (b * Γ.per + k)) turn f i
    let (y, i) ← κ.nonce (lat.g.take 256) f i
    pure (drawn ++ [((⟨y.y.take Γ.l, lat, roundedUp lat.rho 54, { x with direction := [] }⟩ : Drawn), y.cells)], i)) ([], Γ.secret) : Option _)
  let padded := drawn.zipIdx.flatMap fun (x, k) => pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) x.2 (cellPad H ctx seed k Γ.cells))
  pure (padCommit H ctx seed ++ padded, p.put b (.committed (drawn.map (·.1)) seed))

/-- Reveal, on the approved message M. -/
def reveal (msg M : Bytes) : Step Pool := keep p do
  let b ← (p.block msg : Except _ _)
  (need (msg.length = 76) .malformed : Except _ _)
  let .committed drawn seed := p.state[b]! | throw .coordinator
  let r := p.ready; let e := msg.drop 12
  pure (seed, p.put b (.bound drawn seed ⟨e, digest H "glaze-joined/content" [r.last, r.toss, le 4 b, r.set.flatMap two, Γ.mu M, e], Γ.mu M⟩))

/-- The sent score with the challenge c: the share e of E plus the widened score with its dither. -/
def sentScore (c : R) (x : Latent) (e : F) (f : Flow) (i : ℕ) : Run (F × ℕ) := do
  let kc := intProduct κ.kappa c
  (need (sq kc.toList ≤ Γ.row.b ^ 2) .nobody : Except _ _)
  let θ := Glaze.Score.padded Γ.inverse Γ.row.b kc x + Γ.lift - rounded (rounded (x.rho * 2 ^ 16 * x.rho) 64 * Γ.halfT) 96
  let (units, i) ← (Glaze.Score.dithered θ f i : Option _)
  pure (e + units, i)
def score (msg fresh : Bytes) : Step Pool :=
  after p (do
    let b ← p.blockOn msg fresh
    need (msg.length = 12 + Γ.per * Γ.hb) .malformed
    let .bound drawn seed bd := p.state[b]! | throw .coordinator
    pure (b, drawn, seed, bd)) fun (b, drawn, seed, bd) => keep (p.spend Γ b) do
  let f := stream H "glaze-joined/score" [p.ctx κ.id b, p.bytesOf H Γ κ 3 b msg fresh]
  let cts := (cut Γ.hb Γ.per (msg.drop 12)).map (· ++ zeros (64 - Γ.hb))
  let live := cts.map fun ct => decide (Admits Γ.S (challenge Γ.S ct))
  let (scores, _) ← (List.range Γ.per).foldlM (fun (scores, i) k =>
    if live[k]! then (fun (o, i) => (scores ++ [o], i)) <$> sentScore Γ κ (challenge Γ.S cts[k]!) drawn[k]!.latent p.ready.e[b * Γ.per + k]! f i
    else pure (scores ++ [0], i)) ([], 0)
  pure (packF scores, p.put b (.scored (drawn.map fun x => { x with latent := ⟨0, 0, []⟩ }) seed bd ⟨cts, live, scores⟩))

/-- The statement of a member's proof for attempt k of block b. -/
def statement (party b k : ℕ) (content ct : Bytes) (o : F) (link tie : Four) : Option Input := do
  let r := p.ready; let a := b * Γ.per + k
  let binding := digest H "glaze-joined/statement"
    [content, two party, two k, ct.take Γ.hb, packF (o :: List.ofFn link ++ List.ofFn tie), Γ.record]
  pure ⟨p.ctx party b, binding, a, Γ.row, challenge Γ.S ct, ← rotation H r.toss party b, shifts H r.toss party a, ← lambda H r.toss,
    ← upsilon H r.toss party, tie, o, link⟩
/-- A request for Prove: the attempt, its padded sum, the path, all seeds and all scores. -/
def readCall (msg : Bytes) : Option (ℕ × Bytes × List Bytes × Bytes × List F) := do
  let d := depth Γ.per; let x := msg.drop 14; let y := x.drop (Γ.cb + 64 * d)
  guard (msg.length = 14 + Γ.cb + 64 * d + Γ.secret * Γ.signers + (44 * Γ.signers + 7) / 8)
  pure (number ((msg.drop 12).take 2), x.take Γ.cb, cut 64 d (x.drop Γ.cb), y.take (Γ.secret * Γ.signers),
    ← unpackF Γ.signers (y.drop (Γ.secret * Γ.signers)))
def prove (msg fresh : Bytes) : Step Pool :=
  after p (do
    let b ← p.blockOn msg fresh
    let call ← orElse (readCall Γ msg) .malformed
    need (call.1 < Γ.per) .coordinator
    let .scored drawn seed bd sc := p.state[b]! | throw .coordinator
    pure (b, call, drawn, seed, bd, sc)) fun (b, (k, sum, path, seeds, scores), drawn, seed, bd, sc) => keep (p.spend Γ b) do
  let r := p.ready; let a := b * Γ.per + k; let n := Γ.L.block.hash; let ctx := p.ctx κ.id b
  let each := cut Γ.secret r.set.length seeds
  let cms := (r.set.zip each).map fun (i, s) => padCommit H (p.ctx i b) s
  (need (bound H cms (climb (sumNode H) (sumLeaf H r.sid b k sum) k path) = bd.digest ∧ each[p.place]! = seed ∧ sc.live[k]! ∧
    scores[p.place]! = sc.scores[k]! ∧ InWindow Γ scores) .coordinator : Except _ _)
  let cells ← (orElse (openSum H Γ.cells Γ.secret r.sid r.set b k sum seeds) .malformed : Except _ _)
  (need (∃ y ∈ steer Γ.S Γ.file bd.mu cells Γ.signers, y.ct = sc.cts[k]!) .coordinator : Except _ _)
  let st ← (p.statement H Γ κ.id b k bd.content sc.cts[k]! sc.scores[k]! r.own[a / 4]! r.ties[p.place]! : Option _)
  let made ← (GlazeJoined.prove H Γ.L ⟨ctx, r.seeds[b]!, κ.kappa.toList.take 128, r.nu⟩ st r.caps[b]! (leafAt drawn[k]!.fixed r.e r.mu a)
    drawn[k]!.radius (p.bytesOf H Γ κ 4 b msg fresh) : Option _)
  let proof ← (orElse made.toOption .nobody : Except _ _)
  pure (packF (List.ofFn st.link) ++ (Glaze.path (levels (leafNode H n ctx) n (cut n Γ.per r.leaves[b]!)) k).flatten ++ proof,
    (p.spend Γ b).put b (.proved ⟨drawn[k]!.y, bd.content, k, sc.cts[k]!, scores, seeds⟩))

/-- The path and the proof of the member at place l open to the node that it listed for the block. -/
def holds (b : ℕ) (c : Called) (l : ℕ) (link : Four) (reply : Bytes) : Run Unit := do
  let r := p.ready; let n := Γ.L.block.hash; let d := depth Γ.per
  (need (n * d ≤ reply.length) .proof : Except _ _)
  let st ← (p.statement H Γ r.set[l]! b c.attempt c.content c.ct c.scores[l]! link r.ties[l]! : Option _)
  let opened ← (verify H Γ.L st (reply.drop (n * d)) : Option _)
  (need (∃ y ∈ opened, blockNode H n st.context y.1 (climb (leafNode H n st.context) y.2 c.attempt (cut n d reply)) =
    (r.nodes[l]!.drop (n * b)).take n) .proof : Except _ _)
/-- y_1 + c share / scale + masks, modulo the prime. A mask is added toward a higher number and taken away toward a lower one. -/
def respond (label : Bytes) (c : R) (y : List R) : Bytes := pack 20 <| (List.range (Γ.l * 256)).map fun x => ZMod.val <|
  let mask (j : ℕ) : Residue := (number (read (stream H "glaze-joined/mask" [κ.pairs[j]!, label]) (10 * x) 10) : ℕ)
  (((y[x / 256]!)[x % 256]! : ℤ) : Residue) + (((intProduct κ.share[x / 256]! c)[x % 256]! : ℤ) : Residue) * (κ.scale : Residue)⁻¹ +
    (κ.set.map fun j => if κ.id < j then mask j else if j < κ.id then -mask j else 0).sum
/-- n strings, each after its length in two bytes, that fill x. -/
def framed (n : ℕ) (x : Bytes) : Option (List Bytes) :=
  (Parse.all ((List.range n).mapM fun _ => do Parse.take (← Parse.num 2)) x).toOption
def answer (msg : Bytes) : Step Pool :=
  after p (do
    let b ← p.block msg
    let .proved c := p.state[b]! | throw .coordinator
    pure (b, c)) fun (b, c) => keep (p.put b .spent) do
  let r := p.ready; let t := r.set.length; let g := (b * Γ.per + c.attempt) / 4
  let sent := (msg.drop 12).take (22 * t)
  (need (12 + 22 * t ≤ msg.length) .malformed : Except _ _)
  let links ← (orElse ((cut 22 t sent).mapM fun x => (unpackF 4 x).map four) .malformed : Except _ _)
  let places := verified p.place t Γ.T
  let replies ← (orElse (framed places.length (msg.drop (12 + 22 * t))) .malformed : Except _ _)
  (need (links[p.place]! = r.own[g]!) .coordinator : Except _ _)
  (need (links.sum = r.links[g]!) .nobody : Except _ _)
  (places.zip replies).forM fun (l, x) => p.holds H Γ b c l links[l]! x
  let label := digest H "glaze-joined/label" [c.content, two c.attempt, packF c.scores, sent]
  pure (respond H Γ κ label (challenge Γ.S c.ct) c.y, p.put b .spent)
end Pool

/-- What a caller may ask of a signer. An approval names a key, a set and a message. -/
inductive Call
  | take (r : Ready) | retire (b : ℕ) | commit (msg fresh : Bytes) | reveal (msg group : Bytes) (set : List ℕ) (M : Bytes)
  | score (msg fresh : Bytes) | prove (msg fresh : Bytes) | answer (msg : Bytes)
def Signer.step (s : Signer) (c : Call) : Step Signer :=
  let on (f : Pool → Step Pool) : Step Signer := match s.pool with
    | some p => (f p).map fun (r, p) => (r, { s with pool := some p })
    | none => some (.error .coordinator, s)
  match c with
  | .take r => some (if κ.form.1 = 1 ∧ κ.Serves Γ ∧ r.party = κ.id ∧ r.set = κ.set ∧ κ.id ∈ r.set ∧ r.group = κ.group ∧ r.sn = Γ.sn ∧
      r.per = Γ.per ∧ s.last ≠ some r.sid then (.ok [], ⟨some ⟨r, r.set.idxOf κ.id, .replicate r.blocks .fresh⟩, some r.sid⟩) else (.error .key, s))
  | .retire b => on fun p => some (if b < p.state.length then (.ok [], p.spend Γ b) else (.error .coordinator, p))
  | .commit m u => on (·.commit H Γ κ m u)
  | .reveal m g set M => on fun p => if g = κ.group ∧ set = κ.set then p.reveal H Γ m M else some (.error .key, p)
  | .score m u => on (·.score H Γ κ m u)
  | .prove m u => on (·.prove H Γ κ m u)
  | .answer m => on (·.answer H Γ κ m)

/-! ## The coordinator -/

/-- One block at the coordinator. Scores stand by attempt. -/
structure Desk where
  sid : Bytes
  set : List ℕ
  block : ℕ
  (cms sums : List Bytes)
  tree : List (List Bytes)
  (seeds mu : Bytes)
  picks : List (Option Pick)
  scores : List (List F)
namespace Desk
/-- The sums of the padded cells in the replies to Commit, and their tree. -/
def start (sid : Bytes) (set : List ℕ) (b : ℕ) (replies : List Bytes) : Option Desk := do
  guard (replies.length = set.length ∧ ∀ x ∈ replies, x.length = 64 + Γ.per * Γ.cb)
  let v ← replies.mapM fun x => unpack 11 (Γ.per * Γ.cells) (x.drop 64)
  let sums := (List.range Γ.per).map fun k => pack 11 ((List.range Γ.cells).map fun x => (v.map (·[k * Γ.cells + x]!)).sum % 2 ^ 11)
  pure ⟨sid, set, b, replies.map (·.take 64), sums, levels (sumNode H) 64 (sums.zipIdx.map fun (x, k) => sumLeaf H sid b k x), [], zeros 64, [], []⟩
variable (d : Desk)
def revealRequest : Bytes := head d.sid d.block ++ bound H d.cms (Glaze.root d.tree)
def takeSeeds (M : Bytes) (replies : List Bytes) : Bool × Desk :=
  if replies.length = d.cms.length ∧ ∀ l < replies.length, replies[l]!.length = Γ.secret ∧
    padCommit H (context d.sid d.set[l]! d.block) replies[l]! = d.cms[l]! then (true, { d with seeds := replies.flatten, mu := Γ.mu M }) else (false, d)
def pick (k : ℕ) : Option Pick := do
  steer Γ.S Γ.file d.mu (← openSum H Γ.cells Γ.secret d.sid d.set d.block k (← d.sums[k]?) d.seeds) Γ.signers
def scoreRequest (picks : List (Option Pick)) : Bytes × Desk :=
  (head d.sid d.block ++ picks.flatMap (·.elim (zeros Γ.hb) (·.ct.take Γ.hb)), { d with picks, scores := [] })
def takeScores (replies : List Bytes) : Bool × Desk :=
  match (do guard (replies.length = d.cms.length ∧ d.picks.length = Γ.per); replies.mapM (unpackF Γ.per) : Option _) with
  | some v => (true, { d with scores := (List.range Γ.per).map fun k => v.map (·[k]!) })
  | none => (false, d)
def passing : List ℕ := (List.range d.scores.length).filter fun k => d.picks[k]!.isSome ∧ InWindow Γ d.scores[k]!
/-- The first attempt of least score among those that pass. -/
def call : Option ℕ := (d.passing Γ).argmin fun k => d.picks[k]!.elim 0 (·.score)
def proveRequest (k : ℕ) : Bytes := if d.scores.length ≤ k then [] else
  head d.sid d.block ++ two k ++ d.sums[k]! ++ (Glaze.path d.tree k).flatten ++ d.seeds ++ packF d.scores[k]!
def answerRequests (replies : List Bytes) : Option (List Bytes) := do
  guard (replies.length = d.cms.length ∧ ∀ x ∈ replies, 22 ≤ x.length ∧ x.length - 22 < 2 ^ 16)
  pure <| (List.range replies.length).map fun place => head d.sid d.block ++ replies.flatMap (·.take 22) ++
    (verified place replies.length Γ.T).flatMap fun l => two (replies[l]!.length - 22) ++ replies[l]!.drop 22
/-- Combine: the sum of the responses, less c u_0, plus U, modulo the prime and centred, goes to the assembly of a signature. -/
def combine (A : Vector (Vector Fips204.Rq Γ.S.P.l) Γ.S.P.k) (pk : Bytes) (centre : Option (List R)) (k : ℕ) (replies : List Bytes) : Option Bytes := do
  let y ← d.picks[k]?.join
  guard (replies.length = d.cms.length)
  let v ← replies.mapM (unpack 20 (Γ.S.P.l * 256))
  guard (∀ r ∈ v, ∀ x ∈ r, x < 1048573)
  let z : Vector R Γ.S.P.l := .ofFn fun j => .ofFn fun i => ZMod.valMinAbs (n := 1048573)
    ((((v.map (·[j.val * 256 + i.val]!)).sum : ℕ) - (centre.elim 0 fun u => (intProduct u[j.val]! y.c)[i]) + (y.offset[j.val]!)[i] : ℤ))
  Mldsa.assembleOn Γ.S.P A (challenge Γ.S y.ct) pk (y.ct.take Γ.hb) (Fips204.modq z) (.ofFn fun r => y.w1[r.val]!)
end Desk

end Refine.GlazeJoined
