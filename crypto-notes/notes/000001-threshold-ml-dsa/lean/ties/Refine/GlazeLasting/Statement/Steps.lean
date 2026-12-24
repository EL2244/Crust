import Refine.GlazeLasting.Statement.Pool
import Refine.GlazeLasting.Statement.Check
import Refine.GlazeLasting.Statement.Relation
import Refine.GlazeLasting.Statement.Strings
/-! # The state of a signer, and the steps Commit, Reveal and Score (section 9 of specs/glaze-lasting.md)

A step takes the state and the bytes that arrive, and gives a reply or a refusal, and the next state. It has no value if a draw does not end.
Settings, keys, nonces, scores and responses are those of the joined form. -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Rust Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Mldsa (read)
open Glaze (F Four Hash stream two pack roundedUp)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound Scored context cut zeros packF hedge fixing turning shifts padCommit cellPad)

/-! ## States -/

/-- What Prove or Fix keeps. -/
structure Called where
  y : List R
  content : Bytes
  (attempt group : ℕ)
  ct : Bytes
  scores : List F
  link : Four
  first : Bytes
  lanes : Lanes
structure View where
  digest : Bytes
  links : List Four
/-- What Fix keeps. Part is what the prover keeps of its first part. -/
structure Held (Part : Type) where
  called : Called
  part : Part
  (secret path : Bytes)
structure Seen where
  view : View
  strings : Bytes
  sums : List F
structure Opened where
  (strings sent : Bytes)
  positions : List (List ℕ)
structure Weighed where
  called : Called
  view : View
  tossed : Option Opened
inductive Phase (Part : Type)
  | fresh | committed (drawn : List Drawn) (seed : Bytes) | bound (drawn : List Drawn) (seed : Bytes) (bd : Bound)
  | scored (drawn : List Drawn) (seed : Bytes) (bd : Bound) (sc : Scored) | proved (c : Called) | fixed (h : Held Part) | tossed (h : Held Part) (s : Seen)
  | weighed (w : Weighed) (k : Check.Call) | spent
/-- The step that waits for a write of marks. -/
inductive Waiting | multiply | answer (b : ℕ) (w : Weighed) (t : Check.Tested) (proofs : Bytes)
structure Pool (Part : Type) where
  run : Pool.Run
  state : List (Phase Part)
  called : List Bool
  waiting : Option Waiting
structure Signer (Part : Type) where
  pool : Option (Pool Part)
  last : Option Bytes
instance {Part} : Inhabited (Phase Part) := ⟨.spent⟩

abbrev Run := ExceptT Abort Option
abbrev Step (σ : Type) := Option (Except Abort Bytes × σ)
def orElse {α : Type} (x : Option α) (e : Abort) : Except Abort α := x.elim (.error e) .ok
/-- After the tests x, whose refusal leaves the state s, the step goes on as f says. -/
def after {σ α : Type} (s : σ) (x : Except Abort α) (f : α → Step σ) : Step σ := match x with | .ok a => f a | .error e => some (.error e, s)
/-- A step whose refusal leaves the state s. -/
def keep {σ : Type} (s : σ) (x : Run (Bytes × σ)) : Step σ := x.run.map fun | .ok (r, s') => (.ok r, s') | .error e => (.error e, s)

namespace Pool
variable (H : Hash) (Γ : Setting) (κ : Key) {Part : Type} (p : Pool Part)
def put (b : ℕ) (x : Phase Part) : Pool Part := { p with state := p.state.set b x }
/-- The seed, the cap and the padded shares of block b go. -/
def wipe (b : ℕ) : Pool Part := { p with run := p.run.wipe b }
def spend (b : ℕ) : Pool Part := (p.put b .spent).wipe b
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

def commit (msg fresh : Bytes) : Step (Pool Part) := keep p do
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
def reveal (msg M : Bytes) : Step (Pool Part) := keep p do
  let toss ← (p.toss : Except _ _)
  let b ← (p.block msg : Except _ _)
  (need (msg.length = 76) .Form : Except _ _)
  let .committed drawn seed := p.state[b]! | throw .State
  let e := msg.drop 12
  pure (seed, p.put b (.bound drawn seed ⟨e, Strings.content H p.run.sid toss b p.run.ask.set (Γ.mu M) e, Γ.mu M⟩))

def score (msg fresh : Bytes) : Step (Pool Part) :=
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

end Refine.GlazeLasting.Sign
