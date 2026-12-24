import Refine.GlazeLevers.Statement.Phases
import Refine.GlazeSamples.Statement.Desk
/-! # The steps from Prove to Answer (section 5 of specs/glaze-lasting-levers.md, over section 8 of specs/glaze-lasting-samples.md)

O holds the prover and the verifier of a score, and C the calls of Check. -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Rust Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite frame Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (View Asked Taken Run orElse after keep readCall)
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (F Four Hash digest two four depth)
open Glaze.Steering (challenge)
open GlazeJoined (Setting Key Drawn Bound Scored cut packF unpackF padCommit bound climb sumNode sumLeaf openSum steer InWindow levels leafNode
  verified rotation shifts)
open MoulinUnaided.Wire (Fits readMod packMod)
open Strings (lambda firstView secondView label)

namespace Pool
variable (H : Hash) (O : GlazeSamples.Prover.Fns) (C : Check.Fns) (Γ : Setting) (κ : Key) (p : Pool)

/-- The tests of form, and the one act that takes block and group. -/
def take (msg fresh : Bytes) : Except Abort (ℕ × Taken × Pool) := do
  need (∃ x ∈ fresh, x ≠ 0) .Bytes
  let b ← p.block msg
  let x ← orElse (readCall Γ msg) .Form
  need (p.run.ready[b]!.isSome ∧ x.k < Γ.per ∧ p.called[x.group]? = some false) .State
  let .scored drawn seed bd sc := p.state[b]! | throw .State
  pure (b, ⟨drawn, seed, bd, sc, x, p.bytesOf H κ 4 b msg fresh⟩, { p.put b .spent with called := p.called.set x.group true })
/-- The tests of the joined form, with the last opening in the window, and what the call keeps. -/
def calling (b : ℕ) (t : Taken) : Run Called := do
  let r := p.run; let x := t.asked; let k := x.k; let a := b * Γ.per + k
  let (ρ, last) ← (r.ofBlock b : Except _ _)
  let each := cut 32 p.run.size x.seeds
  let cms := (r.ask.set.zip each).map fun (i, s) => padCommit H (p.ctx i b) s
  (need (bound H cms (climb (sumNode H) (sumLeaf H r.sid b k x.sum) k x.path) = t.bd.digest ∧ each[r.place]! = t.seed ∧ t.sc.live[k]! ∧
    x.scores[r.place]! = t.sc.scores[k]! ∧ InWindow Γ (x.scores ++ [ρ.last r.ask.L a])) .State : Except _ _)
  let cells ← (orElse (openSum H Γ.cells 32 r.sid r.ask.set b k x.sum x.seeds) .Form : Except _ _)
  (need (∃ y ∈ steer Γ.S Γ.file t.bd.mu cells Γ.signers, y.ct = t.sc.cts[k]!) .State : Except _ _)
  let lam ← (lambda H (← (p.toss : Except _ _)) a : Option _)
  let first := firstView H t.bd.content last k x.group x.scores
  let lanes ← (Lanes.of H r.ask.L r.ask.far ρ a x.group first : Option _)
  pure ⟨t.drawn[k]!.y, t.bd.content, k, x.group, t.sc.cts[k]!, x.scores, fun j => r.mu[b]! j + lam j * r.e[a]!, first, lanes⟩
/-- The statement of the member at place l, on the digest of the block. -/
def statement (toss last : Bytes) (b : ℕ) (c : Called) (l : ℕ) (link : Four) : Option GlazeSamples.Score.Input := do
  let i := p.run.ask.set[l]!; let a := b * Γ.per + c.attempt; let o := c.scores[l]!
  let binding := digest H "glaze-samples/statement"
    [c.content, last, two i, two c.attempt, c.ct.take Γ.hb, packF (o :: List.ofFn link), Γ.record]
  pure ⟨p.ctx i b, binding, a, p.run.ask.row, challenge Γ.S c.ct, ← rotation H toss i b, toss, shifts H toss i a, ← lambda H toss a, o, link⟩
/-- The own leaf and the path to it. -/
def leaf (b k : ℕ) (x : Drawn) : Merged.Leaf := ⟨x.fixed.a, (x.fixed.j, x.fixed.j'), p.run.e[b * Γ.per + k]!, p.run.mu[b]!⟩
def path (b k : ℕ) : Bytes := (Glaze.path (levels (leafNode H 48 (p.ctx p.run.party b)) 48 (cut 48 Γ.per p.run.leaves[b]!)) k).flatten
/-- The own shares of the differences, under pads on V1. -/
def differences (c : Called) : Run Bytes := do
  let σ ← (orElse p.run.session .State : Except _ _)
  packMod <$> (σ.pairs.padP "glaze-lasting/difference" [c.first] (c.lanes.shares p.run.ask.L σ.slots) : Option _)
/-- The call, its statement and its drawn attempt. -/
def begun (b : ℕ) (t : Taken) : Run (Called × GlazeSamples.Score.Input × Drawn) := do
  let c ← p.calling H Γ b t
  let s ← (p.statement H Γ (← (p.toss : Except _ _)) (← (p.run.ofBlock b : Except _ _)).2 b c p.run.place c.link : Option _)
  pure (c, s, t.drawn[c.attempt]!)

/-- The places of the T - 1 members after the party. -/
def later : List ℕ := (List.range (Γ.T - 1)).map fun i => (p.run.place + 1 + i) % p.run.size
/-- The listed part, and each handed part under its tag, after its length. -/
def proof (l : Loaded) (b : ℕ) (s : GlazeSamples.Score.Input) (k : ℕ) (x : Drawn) (coins : Bytes) : Run Bytes := do
  let σ ← (orElse p.run.session .State : Except _ _)
  let made ← (O.prove s (p.run.places l κ.id b) l.store.own (p.run.block κ b) (p.leaf Γ b k x) x.radius (p.path H Γ b k) coins
    ((p.later Γ).map fun j => (p.run.ask.set[j]!, l.partner p.run.ask.set[j]!)) : Option _)
  let y ← (orElse made.toOption .Nobody : Except _ _)
  pure (y.listed ++ ((p.later Γ).zip y.handed).flatMap fun (j, m) => frame (σ.pairs.hand j 13 y.context m))
def prove (l : Loaded) (msg fresh : Bytes) : Step Pool := after p (p.take H Γ κ msg fresh) fun (b, t, q) => keep (q.wipe b) do
  let (c, s, x) ← q.begun H Γ b t
  let proof ← q.proof H O Γ κ l b s c.attempt x t.coins
  pure (packF (List.ofFn c.link) ++ (← q.differences c) ++ proof, (q.wipe b).put b (.proved c))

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
def weighing (l : Loaded) (b : ℕ) (c : Called) (links : List Four) (sums : List F) (vw : Bytes) : Run (GlazeSamples.Check.Call × Bytes × Pool) := do
  let toss ← (p.toss : Except _ _)
  let lam ← (lambda H toss (b * Γ.per + c.attempt) : Option _)
  let σ ← (orElse p.run.session .State : Except _ _)
  let ((k, out), σ') ← C.check σ l c.group (c.lanes.claims p.run.ask.L p.run.spare sums lam links.sum) vw
  pure (k, out, { p with run := { p.run with session := some σ' } })

def weigh (l : Loaded) (msg : Bytes) : Step Pool :=
  after p (do
    let b ← p.block msg
    let .proved c := p.state[b]! | throw .State
    pure (b, c)) fun (b, c) => let q := p.put b .spent; keep q do
  let n := 22 * p.run.size; let sent := (msg.drop 12).take n; let sums := msg.drop (12 + n)
  (need (msg.length = 12 + n + p.sumsBytes) .Form : Except _ _)
  let (links, df) ← (p.readSums c sent sums : Except _ _)
  let vw := secondView H c.first sent [] sums
  let (k, out, q) ← q.weighing H C Γ l b c links df vw
  pure (out, q.put b (.weighed ⟨c, ⟨vw, links⟩⟩ k))
/-- The tests on the proof of the member at place j that read no digit: counts and ranges, the node, and the tag. -/
def reading (l : Loaded) (b : ℕ) (w : Weighed) (j : ℕ) (listed handed : Bytes) : Run O.Read := do
  let s ← (p.statement H Γ (← (p.toss : Except _ _)) (← (p.run.ofBlock b : Except _ _)).2 b w.called j w.view.links[j]! : Option _)
  (need (32 ≤ handed.length) .Form : Except _ _)
  let d := depth Γ.per
  let made ← (O.read s (p.run.places l p.run.ask.set[j]! b) (48 * d) listed (handed.take (handed.length - 32)) : Option _)
  let x ← (orElse made .Proof : Except _ _)
  (need (nodeOf s.context (climb (leafNode H 48 s.context) (O.leaf x) w.called.attempt (cut 48 d listed)) = p.run.kept j b) .Proof : Except _ _)
  let σ ← (orElse p.run.session .State : Except _ _)
  (need (σ.pairs.handed j 13 (O.context x) handed).isSome .Tag : Except _ _)
  pure x
/-- The verdicts of the digit tests on the proofs, by partner. -/
def verdicts (l : Loaded) (places : List ℕ) (read : List O.Read) : Option (List Bool) :=
  (places.zip read).zipIdx.foldlM (fun v ((j, x), i) => (O.fails x p.run.party i (l.partner p.run.ask.set[j]!)).map
    (v.set (if p.run.place < j then j - 1 else j))) (.replicate (p.run.size - 1) false)
/-- All tests that read no digit, and then the digit tests of all proofs and of Check on block b, with one write. -/
def test (l : Loaded) (b : ℕ) (msg : Bytes) : Option (Except Abort Write × Pool × Loaded) :=
  let q := p.put b .spent; let places := verified p.run.place p.run.size Γ.T
  let n := (p.run.size - 1) * 179; let m := p.run.ask.listed Γ.per; let x := msg.drop (12 + n)
  ExceptT.run (do
    let .weighed w k := p.state[b]! | throw .State
    (need (12 + n + places.length * m ≤ msg.length) .Form : Except _ _)
    let handed ← (orElse (GlazeJoined.Pool.framed places.length (x.drop (places.length * m))) .Form : Except _ _)
    let read ← (places.zip ((cut m places.length x).zip handed)).mapM fun (j, y, z) => p.reading H O Γ l b w j y z
    let σ ← (orElse p.run.session .State : Except _ _)
    let checked ← (C.read σ l k ((msg.drop 12).take n) : Except _ _)
    let failed ← (p.verdicts O l places read : Option _)
    let (t, write, l') ← (C.test σ l checked failed : Except _ _)
    pure (write, { q with waiting := some (.answer w t) }, l') : Run _) |>.map fun
      | .ok (w, q', l') => (.ok w, q', l') | .error e => (.error e, q, l)
/-- The masked response. -/
def respond (w : Weighed) : Bytes := GlazeJoined.Pool.respond H Γ κ (label H w.view.digest) (challenge Γ.S w.called.ct) w.called.y
end Pool

end Refine.GlazeLevers.Sign
