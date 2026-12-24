import Refine.GlazeLevers.Statement.Pool
import Refine.GlazeLevers.Statement.Check
import Refine.GlazeLevers.Statement.Lanes
import Refine.GlazeLasting.Statement.Late
/-! # The state of a signer, and the steps Commit, Reveal and Score (section 5 of specs/glaze-lasting-levers.md, over section 8 of specs/glaze-lasting-samples.md)

A step takes the state and the bytes that arrive, and gives a reply or a refusal, and the next state. It has no value if a draw does not end.
These steps are those of the lasting key, on the pool of this crate. -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Rust Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (View Run orElse after keep)
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Mldsa (read)
open Glaze (F Four Hash stream two pack roundedUp)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound Scored context cut zeros packF hedge fixing turning shifts padCommit cellPad)

/-! ## States -/

abbrev Step := GlazeLasting.Sign.Step
/-- What step 8 keeps. -/
structure Called where
  y : List R
  content : Bytes
  (attempt group : ℕ)
  ct : Bytes
  scores : List F
  link : Four
  first : Bytes
  lanes : Lanes
structure Weighed where
  called : Called
  view : View
inductive Phase
  | fresh | committed (drawn : List Drawn) (seed : Bytes) | bound (drawn : List Drawn) (seed : Bytes) (bd : Bound)
  | scored (drawn : List Drawn) (seed : Bytes) (bd : Bound) (sc : Scored) | proved (c : Called) | weighed (w : Weighed) (k : GlazeSamples.Check.Call) | spent
/-- The step that waits for a write of marks. -/
inductive Waiting | multiply | answer (w : Weighed) (t : GlazeSamples.Check.Tested)
structure Pool where
  run : Pool.Run
  state : List Phase
  called : List Bool
  waiting : Option Waiting
structure Signer where
  pool : Option Pool
  last : Option Bytes
instance : Inhabited Phase := ⟨.spent⟩

namespace Pool
variable (H : Hash) (Γ : Setting) (κ : Key) (p : Pool)
def put (b : ℕ) (x : Phase) : Pool := { p with state := p.state.set b x }
/-- The seed and the padded shares of block b go. -/
def wipe (b : ℕ) : Pool := { p with run := p.run.wipe b }
def spend (b : ℕ) : Pool := (p.put b .spent).wipe b
/-- The block that the head names. -/
def block (msg : Bytes) : Except Abort ℕ := do
  need (12 ≤ msg.length) .Form
  let b := number ((msg.drop 8).take 4)
  need (msg.take 8 = p.run.sid.take 8 ∧ b < p.state.length) .State
  pure b
def toss : Except Abort Bytes := orElse p.run.toss .State
def ctx (party b : ℕ) : Bytes := context p.run.sid party b
/-- The bytes of a call. -/
def bytesOf (step b : ℕ) (msg fresh : Bytes) : Bytes := (hedge H κ step (p.ctx κ.id b ++ msg) fresh).take 32

def commit (msg fresh : Bytes) : Step Pool := keep p do
  (need (∃ x ∈ fresh, x ≠ 0) .Bytes : Except _ _)
  let toss ← (p.toss : Except _ _)
  let b ← (p.block msg : Except _ _)
  (need (msg.length = 12) .Form : Except _ _)
  let .fresh := p.state[b]! | throw .State
  let ctx := p.ctx κ.id b
  let f := stream H "glaze-joined/commit" [ctx, p.bytesOf H κ 2 b msg fresh]
  let seed := read f 0 32
  let turn ← (turning H toss κ.id b : Option _)
  let (drawn, _) ← ((List.range Γ.per).foldlM (fun (drawn, i) k => do
    let x ← fixing H ctx p.run.seeds[b]! (b * Γ.per + k)
    let (lat, i) := Glaze.Sample.latent x (shifts H toss κ.id (b * Γ.per + k)) turn f i
    let (y, i) ← κ.nonce (lat.g.take 256) f i
    pure (drawn ++ [((⟨y.y.take Γ.l, lat, roundedUp lat.rho 54, { x with direction := [] }⟩ : Drawn), y.cells)], i)) ([], 32) : Option _)
  let padded := drawn.zipIdx.flatMap fun (x, k) => pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) x.2 (cellPad H ctx seed k Γ.cells))
  pure (padCommit H ctx seed ++ padded, p.put b (.committed (drawn.map (·.1)) seed))

/-- Reveal, on the approved message M. -/
def reveal (msg M : Bytes) : Step Pool := keep p do
  let toss ← (p.toss : Except _ _)
  let b ← (p.block msg : Except _ _)
  (need (msg.length = 76) .Form : Except _ _)
  let .committed drawn seed := p.state[b]! | throw .State
  let e := msg.drop 12
  pure (seed, p.put b (.bound drawn seed ⟨e, Strings.content H p.run.sid toss b p.run.ask.set (Γ.mu M) e, Γ.mu M⟩))

def score (msg fresh : Bytes) : Step Pool :=
  after p (do
    need (∃ x ∈ fresh, x ≠ 0) .Bytes
    let b ← p.block msg
    need (msg.length = 12 + Γ.per * Γ.hb) .Form
    let .bound drawn seed bd := p.state[b]! | throw .State
    pure (b, drawn, seed, bd)) fun (b, drawn, seed, bd) => keep (p.spend b) do
  let f := stream H "glaze-joined/score" [p.ctx κ.id b, p.bytesOf H κ 3 b msg fresh]
  let cts := (cut Γ.hb Γ.per (msg.drop 12)).map (· ++ zeros (64 - Γ.hb))
  let live := cts.map fun ct => decide (Admits Γ.S (challenge Γ.S ct))
  let (scores, _) ← ExceptT.adapt (fun _ => Abort.Nobody) <| (List.range Γ.per).foldlM (fun (scores, i) k =>
    if live[k]! then (fun (o, i) => (scores ++ [o], i)) <$>
      GlazeJoined.Pool.sentScore Γ κ (challenge Γ.S cts[k]!) drawn[k]!.latent p.run.e[b * Γ.per + k]! f i
    else pure (scores ++ [0], i)) ([], 0)
  pure (packF scores, p.put b (.scored (drawn.map fun x => { x with latent := ⟨0, 0, []⟩ }) seed bd ⟨cts, live, scores⟩))
end Pool

end Refine.GlazeLevers.Sign
