import Refine.GlazeEngine.Statement.Program
import Refine.Glaze.Statement.Public
/-! # A pool on bytes

Section 7 of specs/glaze.md (the coins on the engine), with the steering name of section 7 of specs/glaze-centred.md. A pool is a session of
Refine.MoulinUnaided on an engine E and a program run: nonces, three rounds of the engine, the program and the final check. Then a member adds its
pads and names its coins. H stands for the hashes under Glaze's labels, and O for those of the engine. Of the tests (B0) on a start, text and code
compare set and row with those of the key and do not read its list, which load and Pool1 test. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game.OnEngine (Request coinAt)
open Refine.Glaze (Hash stream digest drawF two)
open Refine.Mldsa (read)

/-! ## The request -/
structure Ask where (set : List ℕ) (attempts chain far : ℕ) (group : Bytes) (signers parties row : ℕ) (tag : Option Bytes)
namespace Ask
variable (H : Hash) (a : Ask)
/-- The group fixes all but the set and the count of blocks. A count that passes a word is cut. -/
def of (Γ : Glaze.Setting) (set : List ℕ) (blocks : ℕ) : Ask :=
  ⟨set, min (blocks * Γ.perBlock) (2 ^ 64 - 1), Γ.chain, Γ.far, digest H "glaze/pool-group" [Γ.pk], Γ.signers, Γ.n, Γ.number, Γ.tag⟩
def model : Request := ⟨a.chain, a.attempts, a.far⟩
/-- The request is not refused. -/
def Placed : Prop := 2 ≤ a.set.length ∧ a.set.length = a.signers ∧ a.set.IsChain (· < ·) ∧ (∀ i ∈ a.set, i < 128 ∧ i < a.parties) ∧
  a.chain ≤ (if a.tag.isSome then 23 else 22) ∧ Fits a.model
def indices : List ℕ := a.set.map (· + 1)
def task : List Bytes := [ascii "glaze/pl", le 1 2, le 1 0, a.group, le 1 a.set.length ++ a.indices.flatMap (le 2),
  digest H "glaze/pool-task" ([le 4 a.attempts, le 2 a.chain, le 8 a.far] ++ a.tag.toList)]
def seed : Bytes := digest H "glaze/engine-crs" [a.group]
def channel (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan :=
  ⟨⟨false, a.indices, 0⟩, place, key, .replicate 64 0, .replicate 64 0, party, some (a.task H), 0, some (a.seed H)⟩
end Ask

/-! ## Name and pads -/
variable (H : Hash)
def poolId (dg : Bytes) : Bytes := read (stream H "glaze/pool-id" [dg]) 0 32
/-- The pads of a pair, 23 values for each of n attempts. The value none stands for a draw that does not end. -/
def padOf (key pool sid : Bytes) (i j n : ℕ) : Option Kept :=
  (drawF (stream H "glaze/pads" [key, pool, sid, two (min i j), two (max i j)]) (23 * n) 0).map (coinAt ·.1)
/-- The coins of member i: its shares u, plus each pad toward a higher number and minus each pad toward a lower one. -/
def padded (a : Ask) (i : ℕ) (pairs : List Bytes) (u : Kept) (sid dg : Bytes) : Option Glaze.Coins := do
  let id := poolId H dg
  let x ← (a.set.erase i).mapM fun j => (fun y => if i < j then y else -y) <$> padOf H pairs[j]! id sid i j a.attempts
  pure ⟨id, a.set, i, a.group, a.chain, a.far, a.tag, (List.range a.attempts).map (Glaze.Play.coin ∘ (u + x.sum))⟩

/-! ## The session -/
inductive Phase (ω : Type)
  | nonces | upload | key | products | program (next : List Fp → Steps (Kept × ω)) | final (r : ℕ) (kept : Kept) (w : ω)
  | done (kept : Kept) (sid dg : Bytes)
/-- What the engine gave the program: the holder's shares and the opened squares. No step reads this record, and the code has none. -/
abbrev Given := Mine × List Fp
/-- own is a member's number with its pair keys. -/
structure Pooling (ε ω : Type) where
  (ask : Ask) (own : Option (ℕ × List Bytes)) (coins : Coins) (prep : Prep ε) (given : Given) (phase : Phase ω)
variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (run : Run ω)
namespace Pooling
variable (ch : Chan) (s : Pooling ε ω) (l : Landed)
def final (r : ℕ) (kept : Kept) (w : ω) : Except Abort (Next × Chan × Pooling ε ω) := do
  let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
  pure (.round round, ch, { s with prep := p, coins := c, phase := .final r kept w })
/-- The program's next round, or the final check. -/
def proceed : Steps (Kept × ω) → Except Abort (Next × Chan × Pooling ε ω)
  | .round x next => pure (.round (Prep.opening O ch x), ch, { s with phase := .program next })
  | .done b => do let (kept, w) ← b; s.final O E ch l 0 kept w
def step : Except Abort (Next × Chan × Pooling ε ω) :=
  let round (before : List Field) (e : EngineStep) (d : List Bytes) := Next.round (withFirst (before ++ E.fields e ch.parties.signers.length) d)
  match s.phase with
  | .nonces => do
    let (c, p, d) ← if ch.party then do
        let c ← s.coins.derive O ch.sid
        (c, ·) <$> s.prep.upload O E ch c 3
      else pure (s.coins, s.prep, [])
    pure (round [commitments 3 .signers .signers] .upload d, ch, { s with coins := c, prep := p, phase := .upload })
  | .upload => do
    let p := { s.prep with listed := some (l, 0) }
    let (p, d) ← if ch.party then p.key O E ch s.coins l 1 else pure (p, [])
    pure (round [tossing' 1 .signers .signers] .jointKey d, ch, { s with prep := p, phase := .key })
  | .key => do
    let (p, d) ← if ch.party then s.prep.multiply O E ch s.coins l else pure (s.prep, [])
    pure (round [] .multiply d, ch, { s with prep := p, phase := .products })
  | .products => do
    let p ← s.prep.takeProducts E ch l 0
    let mine := if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none
    { s with prep := { p with products := [] }, given := (mine, l.values P 0) }.proceed O E ch l (run mine (l.values P 0))
  | .program next => s.proceed O E ch l (next (l.values P 0))
  | .final r kept w => if r = 4 then pure (.done, ch, { s with phase := .done kept ch.sid ch.dg }) else s.final O E ch l (r + 1) kept w
  | .done .. => .error .OutOfTurn
end Pooling
/-- A member ends with its coins, or with none if a draw of pads does not end. The coordinator ends with the name of the pool. -/
def pooling : Session (Pooling ε ω) (Option Glaze.Coins × Given) Bytes where
  step ch s l := s.step O E run ch l
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := match s.phase, s.own with
    | .done kept sid dg, some (i, pairs) => .ok (padded H s.ask i pairs kept sid dg, s.given)
    | _, _ => .error .OutOfTurn
  atCoordinator s := match s.phase with | .done _ _ dg => .ok (poolId H dg) | _ => .error .OutOfTurn
/-- A member starts on its key, the request that its caller approved, the task y and 64 fresh bytes, which it hashes with its own key. ready says that the
reference string in hand serves the pool. -/
def Pooling.party (ready : Prop) (κ : Glaze.Key) (a : Ask) (y seed : Bytes) : Except Abort (Party (Pooling ε ω) × Bytes) := do
  check .Task (a.Placed ∧ y = encode (a.task H) ∧ κ.id ∈ a.set ∧ (∀ j ∈ a.set, j < κ.pairs.length) ∧ κ.group = a.group ∧
    κ.set = a.set ∧ κ.row = a.row ∧ κ.apart ∧ Glaze.OwnApart κ.pairs κ.id ∧ ready)
  let hedged := read (stream H "glaze/hedge" (Glaze.hedgeParts κ.pairs[κ.id]! κ.group κ.id 0 y seed)) 0 64
  let f := stream H "glaze/engine-coins" [hedged, y, two κ.id]
  let c : Coins := ⟨read f 0 64, read f 64 64, fun _ => none⟩
  let key (j : ℕ) := read (stream H "glaze/engine-pair" [κ.pairs[a.set[j]!]!]) 0 32
  begin O (a.channel H (a.set.idxOf κ.id) key true) ⟨a, some (κ.id, κ.pairs), c, .start, (none, []), .nonces⟩
    ⟨nonces .signers, [← c.nonce O (a.task H)]⟩
/-- The coordinator opens a pool, and gives the task. -/
def Pooling.coordinator (a : Ask) : Except Abort (Coordinator (Pooling ε ω) × Bytes) := do
  check .Task a.Placed
  pure (opens (a.channel H 0 (fun _ => []) false) ⟨a, none, .empty, .start, (none, []), .nonces⟩ (nonces .signers), encode (a.task H))
end Refine.GlazeEngine
