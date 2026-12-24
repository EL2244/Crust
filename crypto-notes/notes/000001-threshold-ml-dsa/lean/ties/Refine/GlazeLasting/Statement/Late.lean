import Refine.GlazeLasting.Statement.Steps
import Refine.GlazeLasting.Statement.Strings
/-! # The steps from Prove or Fix to the response (section 9 of specs/glaze-lasting.md)

O holds the provers and verifiers of a merged block, and C the calls of Check. -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Rust Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (F Four Hash digest two four depth)
open Glaze.Steering (challenge)
open GlazeJoined (Setting Key Drawn Bound Scored cut packF unpackF padCommit bound climb sumNode sumLeaf openSum steer InWindow levels leafNode blockNode
  verified rotation shifts)
open MoulinUnaided.Wire (Fits readMod packMod)
open Strings (lambda firstView secondView tossedLanes label)

/-- A request for Prove or Fix: attempt, group, padded sum, path, all seeds and all scores. -/
structure Asked where
  (k group : ℕ)
  sum : Bytes
  path : List Bytes
  seeds : Bytes
  scores : List F
def readCall (Γ : Setting) (msg : Bytes) : Option Asked := do
  let d := Glaze.depth Γ.per; let t := Γ.signers; let n := (44 * t + 7) / 8
  let x := msg.drop 14; let y := x.drop (Γ.cb + 64 * d); let z := y.drop (32 * t)
  guard (msg.length = 14 + Γ.cb + 64 * d + 32 * t + n + 2)
  pure ⟨number ((msg.drop 12).take 2), number (z.drop n), x.take Γ.cb, cut 64 d (x.drop Γ.cb), y.take (32 * t), ← unpackF t (z.take n)⟩
/-- What the step takes from the block, with the request and the hedged bytes of the call. -/
structure Taken where
  drawn : List Drawn
  seed : Bytes
  bd : Bound
  sc : Scored
  asked : Asked
  coins : Bytes

namespace Pool
variable (H : Hash) {O : Relation.Fns} (C : Check.Fns) (Γ : Setting) (κ : Key) (p : Pool O.Part)

/-- The tests of form, and the one act that takes block and group. -/
def take (msg fresh : Bytes) : Except Abort (ℕ × Taken × Pool O.Part) := do
  need (∃ x ∈ fresh, x ≠ 0) .Bytes
  let b ← p.block msg
  let x ← orElse (readCall Γ msg) .Form
  need (p.run.record.isSome ∧ x.k < Γ.per ∧ p.called[x.group]? = some false) .State
  let .scored drawn seed bd sc := p.state[b]! | throw .State
  pure (b, ⟨drawn, seed, bd, sc, x, p.bytesOf H κ 4 b msg fresh⟩, { p.put b .spent with called := p.called.set x.group true })
/-- The tests of the joined form, with the last opening in the window, and what the call keeps. -/
def calling (b : ℕ) (t : Taken) : Run Called := do
  let r := p.run; let x := t.asked; let k := x.k; let a := b * Γ.per + k
  let ρ ← (orElse r.record .State : Except _ _)
  let each := cut 32 p.run.size x.seeds
  let cms := (r.ask.set.zip each).map fun (i, s) => padCommit H (p.ctx i b) s
  (need (bound H cms (climb (sumNode H) (sumLeaf H r.sid b k x.sum) k x.path) = t.bd.digest ∧ each[r.place]! = t.seed ∧ t.sc.live[k]! ∧
    x.scores[r.place]! = t.sc.scores[k]! ∧ InWindow Γ (x.scores ++ [ρ.last r.ask.L a])) .State : Except _ _)
  let cells ← (orElse (openSum H Γ.cells 32 r.sid r.ask.set b k x.sum x.seeds) .Form : Except _ _)
  (need (∃ y ∈ steer Γ.S Γ.file t.bd.mu cells Γ.signers, y.ct = t.sc.cts[k]!) .State : Except _ _)
  let lam ← (lambda H (← (p.toss : Except _ _)) a : Option _)
  let first := firstView H t.bd.content r.last k x.group x.scores
  let lanes ← (Lanes.of H r.ask.L r.ask.far ρ a x.group first : Option _)
  pure ⟨t.drawn[k]!.y, t.bd.content, k, x.group, t.sc.cts[k]!, x.scores, fun j => r.mu[b]! j + lam j * r.e[a]!, first, lanes⟩
/-- The statement of the member at place l. -/
def statement (toss : Bytes) (b : ℕ) (c : Called) (l : ℕ) (link : Four) : Option Merged.Input := do
  let i := p.run.ask.set[l]!; let a := b * Γ.per + c.attempt; let o := c.scores[l]!
  let binding := digest H "glaze-lasting/statement"
    [c.content, p.run.last, two i, two c.attempt, c.ct.take Γ.hb, packF (o :: List.ofFn link), Γ.record]
  pure ⟨p.ctx i b, binding, a, Γ.row, challenge Γ.S c.ct, ← rotation H toss i b, shifts H toss i a, ← lambda H toss a, o, link⟩
/-- The own leaf and the path to it. -/
def leaf (b k : ℕ) (x : Drawn) : Merged.Leaf := ⟨x.fixed.a, (x.fixed.j, x.fixed.j'), p.run.e[b * Γ.per + k]!, p.run.mu[b]!⟩
def path (b k : ℕ) : Bytes := (Glaze.path (levels (leafNode H 48 (p.ctx p.run.party b)) 48 (cut 48 Γ.per p.run.leaves[b]!)) k).flatten
/-- The own shares of the differences, under pads on V1. -/
def differences (c : Called) : Run Bytes := do
  let σ ← (orElse p.run.session .State : Except _ _)
  packMod <$> (σ.pairs.padP "glaze-lasting/difference" [c.first] (c.lanes.shares p.run.ask.L σ.slots) : Option _)
/-- The call, its statement and its drawn attempt. -/
def begun (b : ℕ) (t : Taken) : Run (Called × Merged.Input × Drawn) := do
  let c ← p.calling H Γ b t
  let s ← (p.statement H Γ (← (p.toss : Except _ _)) b c p.run.place c.link : Option _)
  pure (c, s, t.drawn[c.attempt]!)

def prove (msg fresh : Bytes) : Step (Pool O.Part) := after p (p.take H Γ κ msg fresh) fun (b, t, q) => keep (q.wipe b) do
  let (c, s, x) ← q.begun H Γ b t
  let made ← (O.prove (q.run.block κ b) s q.run.caps[b]! (q.leaf Γ b c.attempt x) x.radius t.coins : Option _)
  let proof ← (orElse made.toOption .Nobody : Except _ _)
  pure (packF (List.ofFn c.link) ++ (← q.differences c) ++ q.path H Γ b c.attempt ++ proof, (q.wipe b).put b (.proved c))
def fix (msg fresh : Bytes) : Step (Pool O.Part) := after p (p.take H Γ κ msg fresh) fun (b, t, q) => keep (q.wipe b) do
  let (c, s, x) ← q.begun H Γ b t
  let γ ← (Merged.coefficients H q.run.early s.context : Option _)
  let made ← (O.fix (q.run.block κ b) s q.run.caps[b]! γ (q.leaf Γ b c.attempt x) x.radius t.coins : Option _)
  let part ← (orElse made.toOption .Nobody : Except _ _)
  pure (packF (List.ofFn c.link) ++ O.string part ++ (← q.differences c),
    (q.wipe b).put b (.fixed ⟨c, part, Tossed.callSecret H s.context q.run.seeds[b]!, q.path H Γ b c.attempt⟩))

/-- The count and the bytes of the differences. -/
def count : ℕ := 5 * p.run.ask.L.squares
def sumsBytes : ℕ := (44 * p.count + 7) / 8
/-- The shares of the link, with the own one at the own place, and the sums of the differences. -/
def readSums (c : Called) (sent sums : Bytes) : Except Abort (List Four × List F) := do
  let links ← orElse ((cut 22 p.run.size sent).mapM fun x => (unpackF 4 x).map four) .Form
  need (Fits [.mod Moulin.P p.count] sums) .Form
  need (links[p.run.place]! = c.link) .State
  pure (links, readMod Moulin.P sums)
/-- Check on the three kinds of claims. -/
def weighing (l : Loaded) (b : ℕ) (c : Called) (links : List Four) (sums : List F) (vw : Bytes) : Run (Check.Call × Bytes × Pool O.Part) := do
  let toss ← (p.toss : Except _ _)
  let ρ ← (orElse p.run.record .State : Except _ _)
  let lam ← (lambda H toss (b * Γ.per + c.attempt) : Option _)
  let σ ← (orElse p.run.session .State : Except _ _)
  let ((k, out), σ') ← C.check σ l c.group (c.lanes.claims p.run.ask.L ρ sums lam links.sum) vw
  pure (k, out, { p with run := { p.run with session := some σ' } })

def weigh (l : Loaded) (msg : Bytes) : Step (Pool O.Part) :=
  after p (do
    let b ← p.block msg
    let .proved c := p.state[b]! | throw .State
    pure (b, c)) fun (b, c) => let q := p.put b .spent; keep q do
  let n := 22 * p.run.size; let sent := (msg.drop 12).take n; let sums := msg.drop (12 + n)
  (need (msg.length = 12 + n + p.sumsBytes) .Form : Except _ _)
  let (links, df) ← (p.readSums c sent sums : Except _ _)
  let vw := secondView H c.first sent [] sums
  let (k, out, q) ← q.weighing H C Γ l b c links df vw
  pure (out, q.put b (.weighed ⟨c, ⟨vw, links⟩, none⟩ k))
/-- Call toss. -/
def call (msg : Bytes) : Step (Pool O.Part) :=
  after p (do
    let b ← p.block msg
    let .fixed h := p.state[b]! | throw .State
    pure (b, h)) fun (b, h) => keep (p.put b .spent) do
  let sent := (msg.drop 12).take (22 * p.run.size); let strings := (msg.drop (12 + 22 * p.run.size)).take (48 * p.run.size)
  let sums := msg.drop (12 + 70 * p.run.size)
  (need (msg.length = 12 + 70 * p.run.size + p.sumsBytes) .Form : Except _ _)
  let (links, df) ← (p.readSums h.called sent sums : Except _ _)
  (need ((cut 48 p.run.size strings)[p.run.place]! = O.string h.part) .State : Except _ _)
  pure (h.secret ++ (p.run.halves.drop (48 * b)).take 48, p.put b (.tossed h ⟨⟨secondView H h.called.first sent strings sums, links⟩, strings, df⟩))
def «open» (l : Loaded) (msg : Bytes) : Step (Pool O.Part) :=
  after p (do
    let b ← p.block msg
    let .tossed h s := p.state[b]! | throw .State
    pure (b, h, s)) fun (b, h, s) => let q := p.put b .spent; keep q do
  let r := p.run; let sent := cut 80 p.run.size (msg.drop 12); let secrets := sent.flatMap (·.take 32)
  (need (msg.length = 12 + 80 * p.run.size) .Form : Except _ _)
  (need (∀ j < p.run.size, Tossed.node H (p.ctx r.ask.set[j]! b) (sent[j]!.drop 32) (sent[j]!.take 32) = p.run.entryOf r.list j b) .Opening : Except _ _)
  let P ← (orElse (r.ask.set.mapM (Merged.positions H r.sid b s.view.digest secrets)) .Nobody : Except _ _)
  let (k, out, q) ← q.weighing H C Γ l b h.called s.view.links s.sums (tossedLanes H r.sid b s.view.digest secrets)
  pure (out ++ h.path ++ O.opened h.part P[r.place]!, q.put b (.weighed ⟨h.called, s.view, some ⟨s.strings, msg.drop 12, P⟩⟩ k))

/-- The column tests of Check on block b. The proofs wait for the write of marks. -/
def test (l : Loaded) (b : ℕ) (msg : Bytes) : Option (Except Abort Write × Pool O.Part × Loaded) :=
  let q := p.put b .spent; let n := (p.run.size - 1) * Check.size p.run.ask.plan.lanes
  ExceptT.run (do
    let .weighed w k := p.state[b]! | throw .State
    (need (12 + n ≤ msg.length) .Form : Except _ _)
    let σ ← (orElse p.run.session .State : Except _ _)
    let ((t, write, l'), σ') ← C.test σ l k ((msg.drop 12).take n)
    pure (write, { q with run := { p.run with session := some σ' }, waiting := some (.answer b w t (msg.drop (12 + n))) }, l') : Run _) |>.map fun
      | .ok (w, q', l') => (.ok w, q', l') | .error e => (.error e, q, l)
/-- Whether path and proof of the member at place j open to its node, or in the tossed form to its string and its half. -/
def holds (b : ℕ) (w : Weighed) (j : ℕ) (reply : Bytes) : Option Bool := p.run.toss.elim (some false) fun toss => do
  let s ← p.statement H Γ toss b w.called j w.view.links[j]!
  let d := depth Γ.per; let proof := reply.drop (48 * d)
  let root (leaf : Bytes) := climb (leafNode H 48 s.context) leaf w.called.attempt (cut 48 d reply)
  if reply.length < 48 * d then pure false else match w.tossed with
    | none => (O.verify s proof).map fun y => decide (∃ x ∈ y, blockNode H 48 s.context x.1 (root x.2) = p.run.entryOf p.run.list j b)
    | some o => do
      let y ← O.verifyTossed s (p.run.entryOf p.run.roots j b) (← Merged.coefficients H p.run.early s.context) o.positions[j]! proof
      pure (decide (∃ x ∈ y, x.2 = (cut 48 p.run.size o.strings)[j]! ∧ Tossed.half H s.context x.1.1 (root x.1.2) = (cut 80 p.run.size o.sent)[j]!.drop 32))
/-- The proofs of the T - 1 members before the party, and the masked response. -/
def respond (b : ℕ) (w : Weighed) (proofs : Bytes) : Run Bytes := do
  let places := verified p.run.place p.run.size Γ.T
  let replies ← (orElse (GlazeJoined.Pool.framed places.length proofs) .Form : Except _ _)
  (places.zip replies).forM fun (j, x) => do (need ((← (p.holds H Γ b w j x : Option _)) = true) .Proof : Except _ _)
  pure (GlazeJoined.Pool.respond H Γ κ (label H w.view.digest) (challenge Γ.S w.called.ct) w.called.y)
end Pool

end Refine.GlazeLasting.Sign
