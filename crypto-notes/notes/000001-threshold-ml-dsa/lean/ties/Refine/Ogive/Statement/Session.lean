import Refine.Ogive.Statement.Desk
/-! # The coordinator's side of one list (section 12) -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)
open AllLive.Tie (polys)

/-- The most places of a list, the numbers of picks in the first stage and in later ones, and w. -/
structure Plan where (places first later slots : ℕ)
inductive Awaits | list | test | call deriving DecidableEq
/-- A place of the last stage, with its pick and shift. -/
structure Place where (k : ℕ) (pick : Pick) (shift : Vec 5 ℤ) deriving Inhabited
/-- One list at the coordinator. done counts the places that requests have named, and called is a place of the stage. digests holds
pb of each of three signers, or the chain value of each of two pairs, and taken the link strings of the named pool. -/
structure Session where
  (gid pool : Bytes) (plan : Plan) (ctx msg mu d1 : Bytes) (attempts : List Opened) (awaits : Awaits) (coin : Bytes) (done : ℕ)
  (stage : List Place) (called : ℕ) (digests : List Bytes) (taken : Bytes)
/-- What follows the replies of a step. -/
inductive Next
  | test (s : Session) (requests : List Bytes) | call (s : Session) (requests : List Bytes)
  | released (sig : Option Bytes) (requests : List Bytes) | spent (id : Bytes)
def Session.id (s : Session) : Bytes := nameOf s.d1

variable (φ : Fns) (c : Coordinator)
/-! ## List -/
/-- The named pool, then the other pools of the attempts in the order of their first use. -/
def poolNames (pool : Bytes) (l : List Opened) : List Bytes := l.foldl (fun ps x => if x.pool ∈ ps then ps else ps ++ [x.pool]) [pool]
def listRequest (pool : Bytes) (S approvers w : ℕ) (l : List Opened) (ctx msg : Bytes) : Bytes :=
  let ps := poolNames pool l
  pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 (ps.length - 1) ++ ps.tail.flatten ++ le 1 l.length ++
    l.flatMap (fun x => le 1 (ps.idxOf x.pool) ++ le 2 x.j) ++ le 1 ctx.length ++ ctx ++ msg
/-- The List request on the oldest free attempts, within the kits that the named pool has left. -/
def Coordinator.list (pool : Bytes) (approvers : ℕ) (plan : Plan) (ctx msg : Bytes) : Step (Coordinator × Session × Bytes) := do
  let τ := c.g.τ
  let x := c.pools[← c.pool pool]!
  let l := c.free.take (min plan.places (if τ.form = .three then min (x.seen.kits - x.counter) 64 else 64))
  need (l ≠ [] ∧ ctx.length ≤ 255 ∧ (τ.form = .three ∨ x.taken ≠ []) ∧ approvers &&& c.set = approvers ∧ size approvers = τ.T ∧
    (if τ.form = .slots then 1 ≤ plan.slots ∧ plan.slots ≤ 8 else plan.slots = 0) ∧ plan.first ≠ 0 ∧ plan.later ≠ 0) .refused
  let mu := muOf c.g.tr ctx msg
  let d1 := listDigest φ c.g x.seen.pid ⟨c.set, approvers, ctx, msg, pool, plan.slots, l.map fun y => (y.pool, y.j)⟩ mu (l.map (·.ct))
  pure ({ c with free := c.free.drop l.length }, ⟨c.g.gid, pool, plan, ctx, msg, mu, d1, l, .list, [], 0, [], 0, [d1, d1, d1], x.taken⟩,
    listRequest pool c.set approvers plan.slots l ctx msg)

namespace Session
variable (s : Session) (r : List Bytes)
/-! ## Stages -/
/-- The coin from the replies to List. -/
def coinOf (form : Form) : Bytes :=
  let led (p : ℕ) := (r[p]!).take 32
  let held (p : ℕ) := (r[p]!).drop 32
  if form = .three then (List.range 3).flatMap fun g => xor (led g) (held ((g + 1) % 3))
  else (List.range 2).flatMap fun g => xor (xor (led (2 * g)) (led (2 * g + 1))) (xor (held (2 - 2 * g)) (held (3 - 2 * g)))
/-- The places with a pick among the next n. -/
def found (n : ℕ) : List Place := (List.range' s.done n).filterMap fun k =>
  (pick φ c.g s.mu (s.attempts[k]!).w s.coin s.d1 k).map fun y => ⟨k, y.1, y.2⟩
/-- The requests of three signers, which enter pb. -/
def ask (head : Bytes) (tails : List Bytes) : Session × List Bytes :=
  let out := tails.map (s.id ++ head ++ ·)
  ({ s with digests := List.zipWith (asked φ) s.digests out }, out)
/-- The requests for the next stage, each with its tail, or the end of the list. A stage takes places until it holds the wanted
number of picks, within the list and the kits that are left. -/
def test (tails : List Bytes) : Step (Coordinator × Next) := do
  let a ← c.pool s.pool
  let x := c.pools[a]!
  let wanted := if 0 < s.plan.slots then 64 else if s.done = 0 then s.plan.first else s.plan.later
  let stop := if c.g.τ.form = .three then min s.attempts.length (s.done + (x.seen.kits - x.counter)) else s.attempts.length
  let n := sInf {n | stop ≤ s.done + n ∨ wanted ≤ (s.found φ c n).length}
  let t := { s with done := s.done + n, stage := s.found φ c n, awaits := .test }
  if t.stage = [] then pure (c, .spent s.id)
  else if c.g.τ.form = .three then
    let y := t.ask φ (le 1 n ++ le 2 x.counter) tails
    pure ({ c with pools := c.pools.set a { x with counter := x.counter + t.stage.length } }, .test y.1 y.2)
  else pure (c, .test t (tails.map (s.id ++ le 1 s.done ++ le 1 n ++ ·)))

/-! ## The signature -/
/-- The attempts after place k that are free again: those of pools that have not ended. While the parties wait for showings their list is open, and it
ends whole with the pool of any of its attempts. -/
def freed (k : ℕ) (showings : List Bytes) : List Opened :=
  if showings = [] ∨ ∀ a ∈ s.attempts, c.Keeps a then (s.attempts.drop (k + 1)).filter c.Keeps else []
/-- The sum of the parts, the shift and the offset modulo p', then Combine and Verify. -/
def finish (parts : List (List ℕ)) (showings : List Bytes) : Coordinator × Next :=
  let x := s.stage[s.called]!
  let y := addHalves c.g.τ.form P (parts[·]!)
  let v (p : Fin (5 * 256)) : ℤ := (((y.1 ++ y.2)[p.val]! : ℕ) + x.shift p + centred (Rime.shiftOf x.pick.offset) p) % P
  if 160 ≤ #{p | P / 4 < v p ∧ v p < P - P / 4} ∧ showings ≠ [] then (c, .spent s.id) else
  let sig := Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used c.g.pk x.pick.ctilde (polys (modq fun p => modpm (v p) P))
    (polys fun p => ((x.pick.w1 p).val : ℤ))
  ({ c with free := s.freed c x.k showings ++ c.free }, .released (sig.filter fun σ =>
    Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.g.pk s.msg σ s.ctx = some (some true)) showings)

/-! ## Three signers -/
/-- The value o of group g at place k of a stage of n places. -/
def value (ρ : Row) (n g k : ℕ) : ℕ :=
  subMod (field r[g]! (ρ.bits * k) ρ.bits) (field r[(g + 1) % 3]! (ρ.bits * (n + k)) ρ.bits) ρ.G
/-- The bits k to n - 1 of entry x at place k in the reply of place p. Entry G is the pad. -/
def entryOf (ρ : Row) (n p k x : ℕ) : ℕ :=
  field r[p]! (2 * n * ρ.bits + (ρ.G + 1) * (∑ j ∈ range k, (n - j)) + (n - k) * x) (n - k) <<< k
/-- The word of a stage. -/
def word (ρ : Row) (n : ℕ) : ℕ := ((List.range 3).flatMap fun p => upTo n fun k =>
  entryOf r ρ n p k (value r ρ n ((p + 1) % 3) k) ^^^ entryOf r ρ n p k ρ.G).foldl (· ^^^ ·) 0
def scored : Step (Coordinator × Next) := do
  let ρ := c.g.τ.row
  let n := s.stage.length
  c.lengths r ((ρ.replyBits n + 7) / 8)
  need (∀ p < 3, HoldsBits r[p]! (ρ.replyBits n)) .malformed
  let told := upTo 3 fun p => pack ρ.bits (upTo n (value r ρ n ((p + 1) % 3)))
  if word r ρ n = 0 then s.test φ c told else
  let k := sInf {e | (word r ρ n).testBit e}
  let y := { s with called := k, awaits := .call }.ask φ (le 1 (k + 1)) told
  pure (c, .call y.1 y.2)
/-- The seal of place l, from the keys of its two partners. -/
def sealOf (l : ℕ) : Bytes :=
  let key (p : ℕ) := part r[p]! (1600 + 32 * (partners .three p).idxOf l) 32
  xor (key (partners .three l)[0]!) (key (partners .three l)[1]!)
def unsealed : Step (Coordinator × Next) := do
  c.lengths r 1664
  let parts ← (List.range 3).mapM fun p => do
    let m ← must .malformed (unpack20 ((r[p]!).take 1600))
    pure (minus P m (sealing φ s.digests[p]! c.places[p]! (sealOf r p)))
  pure (s.finish c parts (upTo 3 fun p => s.id ++ sealOf r p))

/-! ## Two pairs -/
/-- The link string of place p. -/
def link (p : ℕ) : Bytes := part s.taken (32 * p) 32
/-- The keys of the parties outside group g. -/
def far (key : ℕ → Bytes) (g : ℕ) : Bytes := key (2 - 2 * g) ++ key (3 - 2 * g)
/-- The first chain values, from mate and start at the head of each reply. -/
def began : Session :=
  let ch (g : ℕ) := chainBegin φ c.g.τ.form (withCoin φ c.g s.d1 s.coin) (single c.places[2 * g]! ||| single c.places[2 * g + 1]!)
    ((r[2 * g]!).take 32 ++ (r[2 * g + 1]!).take 32 ++ far (fun p => part r[p]! 32 32) g)
  { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) }
/-- The call at the first pass, on the opened keys. In the form slots the slots from the places start g open at once. -/
def passed (key : ℕ → Bytes) (start : ℕ → ℕ) : Step (Coordinator × Next) := do
  let shown (g : ℕ) := showing φ c.g.τ.form s.digests[g]! (far key g)
  let out := upTo 4 fun p => s.id ++ le 1 (s.stage[s.called]!).k ++ shown (p / 2)
  if s.plan.slots = 0 then pure (c, .call { s with awaits := .call } out) else
  let parts ← (List.range 4).mapM fun p => must .nobody (unpack20
    (xor (slotPad φ c.g.τ.form s.digests[p / 2]! (shown (p / 2)) c.places[p]! (s.link p)) (part r[p]! (start (p / 2)) 1600)))
  pure (s.finish c parts out)
/-- The bodies of the places m of a stage in turn, where the flags start at byte a and u counts the passes of each group. -/
def walk (a : ℕ) : List ℕ → Session → (ℕ → ℕ) → Step (Coordinator × Next)
  | [], s, _ => s.test φ c (List.replicate 4 [])
  | m :: rest, s, u =>
    let n := s.stage.length
    let pad (p : ℕ) := bodyPad φ c.g.τ.form s.digests[p / 2]! c.places[p]! (s.link p)
    let flag (p : ℕ) := bitAt (pad p) 0 ^^ bitAt r[p]! (8 * a + m)
    let key (p : ℕ) := xor ((pad p).drop 1) (part r[p]! (a + (n + 7) / 8 + 32 * m) 32)
    let ch (g : ℕ) := chainNext φ c.g.τ.form s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then far key g else zeros 64)
    let u' (g : ℕ) := u g + (flag (2 * g)).toNat
    if flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3 then .error .nobody
    else if flag 0 ∧ flag 2 then { s with called := m }.passed φ c r key fun g => a + (n + 7) / 8 + 32 * n + 1600 * u g
    else if 0 < s.plan.slots ∧ (u' 0 = s.plan.slots ∨ u' 1 = s.plan.slots) then .ok (c, .spent s.id)
    else walk a rest { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) } u'
/-- The replies to Flags. A reply counts as the first one while the chain value of group 0 is d1. -/
def flagged : Step (Coordinator × Next) := do
  let n := s.stage.length
  let a := if s.digests[0]! = s.d1 then 64 else 0
  c.lengths r (a + (n + 7) / 8 + 32 * n + 1600 * s.plan.slots)
  need (∀ p < 4, HoldsBits (part r[p]! a ((n + 7) / 8)) n) .malformed
  walk φ c r a (List.range n) (if a = 0 then s else s.began φ c r) fun _ => 0
def answered : Step (Coordinator × Next) := do
  c.lengths r 1600
  let parts ← (List.range 4).mapM fun p => must .malformed (unpack20 r[p]!)
  pure (s.finish c parts [])

/-- The step on the replies of all places to the last requests. -/
def step : Step (Coordinator × Next) := do
  need (s.gid = c.g.gid) .refused
  let _ ← c.pool s.pool
  match s.awaits with
  | .list => do
    c.lengths r 64
    let coin := coinOf r c.g.τ.form
    { s with coin }.test φ c (List.replicate r.length coin)
  | .test => if c.g.τ.form = .three then s.scored φ c r else s.flagged φ c r
  | .call => if c.g.τ.form = .three then s.unsealed φ c r else s.answered c r
end Session

/-! ## The claims -/
def plan (x : session.Plan) : Plan := ⟨x.places.val, x.first.val, x.later.val, x.slots.val⟩
def IsNext (R : session.Session → Session → Prop) : session.Next → Next → Prop
  | .Test x v, .test s b | .Call x v, .call s b => R x s ∧ Sames v b
  | .Released x v, .released σ b => x.map (bytes ·.val) = σ ∧ Sames v b
  | .Spent x, .spent id => bytes x.val = id
  | _, _ => False
/-- The calls on a list at a coordinator under the relation desk. run τ reads a session that began under the terms τ. -/
structure SessionClaims [ogive.Ext] (desk : coordinator.Coordinator → Coordinator → Prop)
    (run : Terms → session.Session → Session → Prop) : Prop where
  list : ∀ y c pool approvers p (ctx msg : Slice U8), desk y c → msg.length ≤ cap →
    session.Coordinator.list y pool approvers p ctx msg ⦃ r y' => Moved desk (Sends (run c.g.τ)) c
      (c.list φ (bytes pool.val) approvers.val (plan p) (bytes ctx.val) (bytes msg.val)) r y' ⦄
  id : ∀ τ x s, run τ x s → session.Session.name x ⦃ r => bytes r.val = s.id ⦄
  /-- One name of a key has one set of terms, and the stock has room. -/
  step : ∀ τ x s y c (replies : Slice (alloc.vec.Vec U8)), run τ x s → desk y c → (s.gid = c.g.gid → τ = c.g.τ) →
    c.free.length ≤ cap → session.Session.step x y replies ⦃ r y' =>
      Moved desk (IsNext (run τ)) c (s.step φ c (owned replies.val)) r y' ⦄
/-- A signature that a step gives passes Verify of FIPS 204 under the key, on the context and message of the session. -/
def Verifies : Prop := ∀ φ c (s : Session) r c' σ b, s.step φ c r = .ok (c', .released (some σ) b) →
  Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.g.pk s.msg σ s.ctx = some (some true)
end Refine.Ogive
