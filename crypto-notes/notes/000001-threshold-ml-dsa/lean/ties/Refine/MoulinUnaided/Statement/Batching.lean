import Refine.MoulinUnaided.Statement.Store
import Refine.MoulinUnaided.Statement.Signing
/-! # A batch on bytes

Section 7. After the final check the messages are those of BatchShare in the model, written in the code's order and
padded. Void attempts are left out, and the others keep their numbers. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- What the program of a batch leaves: the holder's shares in the model's form, and the attempts that are not void. -/
abbrev BatchKept := Fetched × List Slot
/-- The program of a batch, on a party's shares of fresh values and products with the flag of the least party, or on none
at the coordinator, and on the opened products. -/
abbrev BatchRun (ω : Type) := Option (List Fp × List Fp × Bool) → List Fp → Steps (BatchKept × ω)
/-- The round whose reply the session awaits. -/
inductive BatchPhase (ω : Type)
  | nonces | upload | key | products | program (next : List Fp → Steps (BatchKept × ω))
  | final (r : ℕ) (kept : BatchKept) (w : ω) | load (kept : BatchKept) | commit (k : Checking) (b : Batch)
  | «open» (k : Checking) (commits : Landed) (b : Batch)
/-- The number of attempts, the parameter set, the key with its key file, and the party's stored shares. -/
structure Batching (ε ω : Type) where
  (n : ℕ) (k : Size) (pk : PK) (keyFile : Bytes) (sh : Auth) (sq : Vec 5 Fq) (coins : Coins) (prep : Prep ε)
  phase : BatchPhase ω
  ready : Option Batch
/-- The first 5,895 values as sums D. -/
def authOf (v : List Fp) : Auth :=
  let x := chunk 5895 v 0; (fun j => group x j, group x 982, fun j => group x (983 + j))
def slotNo (a : Slot) : ℕ := 4 * a.1 + a.2

variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (run : BatchRun ω)
namespace Batching
variable (ch : Chan) (s : Batching ε ω) (l : Landed)
def opening (step : EngineStep) (before : List Field) (d : List Bytes) : Round :=
  withFirst (before ++ E.fields step ch.parties.signers.length) d
/-- The shares after the final check, with the pads of the nonces and of s₁ and the dithers drawn on the digest. -/
def loadedShares (kept : BatchKept) : Except Abort Fetched := do
  let lw := ch.parties.lw O
  let z := List.ofFn (ch.zero O "nonce-pad" [ch.dg, lw] P (2816 * kept.2.length))
  let dk ← (if kept.2 = [] then pure [] else due (s.coins.key .dither))
  let f (d j : ℕ) := O.prf dk (purpose "draw") [ascii "dither", le 2 (4 * d + j), ch.dg]
  pure { kept.1 with
    pads := (fun a => let x := z.drop (2816 * kept.2.idxOf a); (chunk 1280 x 0, chunk 1536 (x.drop 1280) 0),
      ch.zero O "share" [ch.dg, lw] q 1280)
    dithers := fun a => (fun i => wideDraw s.k.row.d₁ (f (2 * slotNo a)) i, fun i => wideDraw s.k.row.d₂ (f (2 * slotNo a + 1)) i) }
/-- The loading round. -/
def load (kept : BatchKept) : Except Abort (Round × Batching ε ω) := do
  let fs := [Field.values (5895 + 768 * kept.2.length)]
  if ch.party then
    let me ← s.loadedShares O ch kept
    let v := me.batch.first (ch.parties.weight Fp ch.place • s.sh) fun a => packed s.pk.A (me.lifted (ch.place = 0) s.k a)
    let x := List.ofFn (authValues (v .load)) ++ kept.2.flatMap fun a => List.ofFn (v .dw a)
    pure (⟨fs, [packMod (ch.pad O "load" [ch.dg, ch.parties.lw O] x)]⟩,
      { s with coins := s.coins.erase .dither, phase := .load (me, kept.2) })
  else pure (withFirst fs [], { s with phase := .load kept })
def final (r : ℕ) (kept : BatchKept) (w : ω) : Except Abort (Round × Batching ε ω) :=
  if r = 5 then s.load O ch kept else do
    let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
    pure (round, { s with prep := p, coins := c, phase := .final r kept w })
/-- The program's next round, or the start of the final check. -/
def proceed : Steps (BatchKept × ω) → Except Abort (Round × Batching ε ω)
  | .round x next => pure (Prep.opening O ch x, { s with phase := .program next })
  | .done b => do let (kept, w) ← b; s.final O E ch l 0 kept w
/-- The attempts on the returned sums, and the check on the loaded key. -/
def checkKey (kept : BatchKept) : Except Abort (Round × Batching ε ω) := do
  let sums := l.values P 0; let D := authOf sums; let me := kept.1; let first : Bool := ch.party ∧ ch.place = 0
  let item (a : Slot) : Item :=
    ⟨chunk 768 (sums.drop 5895) (kept.2.idxOf a), liftVec s.k.lift₁ (me.pub a).1 0, me.attempt first s.k s.pk.A a⟩
  let (k, round) ← Checking.start O ch "load-commit" "load-open" (if ch.party then some (s.coins, me.batch.check D) else none)
  let b : Batch := ⟨⟨ch.party, first, s.k, s.pk, D.1, ch.parties.weight Fq ch.place • s.sq + me.pads.2⟩,
    { ch with task := none, next := 1 },
    (List.range s.n).map fun i => (kept.2.find? (slotNo · = i)).map item, s.keyFile⟩
  pure (round, { s with coins := s.coins.erase .check, phase := .commit k b })
/-- The rounds before the last. -/
def next : Except Abort (Round × Batching ε ω) := match s.phase with
  | .nonces => do
    let s := { s with phase := .upload }; let round := opening E ch .upload [commitments 3 .signers .signers]
    if ch.party then
      let c ← s.coins.derive O ch.sid
      let (p, d) ← s.prep.upload O E ch c 3
      pure (round d, { s with coins := c, prep := p })
    else pure (round [], s)
  | .upload => do
    let p := { s.prep with listed := some (l, 0) }
    let (p, d) ← if ch.party then p.key O E ch s.coins l 1 else pure (p, [])
    pure (opening E ch .jointKey [tossing' 1 .signers .signers] d, { s with prep := p, phase := .key })
  | .key => do
    let (p, d) ← if ch.party then s.prep.multiply O E ch s.coins l else pure (s.prep, [])
    pure (opening E ch .multiply [] d, { s with prep := p, phase := .products })
  | .products => do
    let p ← s.prep.takeProducts E ch l 0
    let mine := if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none
    { s with prep := { p with products := [] } }.proceed O E ch l (run mine (l.values P 0))
  | .program next => s.proceed O E ch l (next (l.values P 0))
  | .final r kept w => s.final O E ch l (r + 1) kept w
  | .load kept => s.checkKey O ch l kept
  | .commit k b => pure (k.open ⟨[], []⟩, { s with phase := .open k l b })
  | .open .. => .error .OutOfTurn
end Batching
/-- The session. Both roles end with the ready batch, on the digest after the check. -/
def batching : Session (Batching ε ω) Batch Batch where
  step ch s l := match s.phase with
    | .open k commits b => do
      k.settle O ch.sid commits l
      pure (.done, ch, { s with ready := some { b with ch := { ch with task := none, next := 1 } } })
    | _ => do let (r, s) ← s.next O E run ch l; pure (.round r, ch, s)
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := due s.ready
  atCoordinator s := due s.ready
/-- C1 for a batch of the key set 0. -/
def Job.Batches (j : Job) (com : Com) (g : Group) : Prop := j.kind = 2 ∧ j.title = g.title ∧ j.committee = g.committee ∧
  com.Quorum j.signers ∧ 0 < j.attempts ∧ j.attempts ≤ 32 ∧ j.attempts % 4 = 0 ∧ g.committee = com.hash O
def Batching.new (j : Job) (com : Com) (g : Group) (sh : Auth) (sq : Vec 5 Fq) (c : Coins) : Batching ε ω :=
  ⟨j.attempts, sizeFor j.signers.length, g.pk, g.keyFile O com.order, sh, sq, c, .start, .nonces, none⟩
/-- A signer starts on the task y with a fresh string. ready says that the reference string in hand serves the task. -/
def Batching.party (ready : Job → Prop) (id : Identity) (s : Share) (y fresh : Bytes) : Except Abort (Party (Batching ε ω) × Bytes) := do
  let j ← Job.admit y; let c : Coins := ⟨id.hk, fresh, fun _ => none⟩
  check .Task (j.Batches O s.com s.group)
  let ch := j.channel 0 (← j.place s.index) (s.keyFor j.signers) true s.group.seed
  check .Task ((← s.com.place id.pub) + 1 = s.index)
  check .Task (ready j)
  begin O ch (.new O j s.com s.group s.sh s.sq c) ⟨nonces .signers, [← c.nonce O j.parts]⟩
/-- The coordinator opens a batch, and gives the task. -/
def Batching.coordinator (com : Com) (g : Group) (S : List ℕ) (n : ℕ) : Except Abort (Coordinator (Batching ε ω) × Bytes) := do
  let j : Job := ⟨2, n, g.committee, S, g.title, []⟩
  check .Task (j.Batches O com g)
  pure (opens (j.channel 0 0 (fun _ => []) false g.seed) (.new O j com g 0 0 .empty) (nonces .signers), encode j.parts)
end Refine.MoulinUnaided.Wire
