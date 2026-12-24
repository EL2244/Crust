import Refine.MoulinBlock.Statement.Signing
import Refine.MoulinUnaided.Statement.Batching
/-! # A block on bytes

Sections 1 and 2 of specs/moulin-block.md. A block runs as a batch, on a task of the kind 5 and on its own program, which reads
toss 1. After the final check the messages are those of BatchShare in the model, written in the code's order and padded. Void
attempts are left out, and the others keep their numbers. The tests of C1 on stored state are the caller's. -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical
open Refine.MoulinUnaided (authValues)
open Refine.MoulinUnaided.Wire hiding signing
open _root_.MoulinUnaided (Auth)
open _root_.Block (Fetched packed)
open MoulinTracked.Signer (Slot)

/-! ## The task -/
/-- The parts of the task of the kind 5 on the data of the batch j. -/
def parts (j : Job) : List Bytes := { j with kind := 5 }.parts
/-- C1: the batch whose task the bytes y write, in at most 512 bytes. -/
def admit (y : Bytes) : Except Abort Job := if 512 < y.length then .error .Task else
  if h : ∃ j : Job, j.Formed ∧ j.kind = 2 ∧ encode (parts j) = y then .ok h.choose else .error .Task
/-- C1: the key is the committee's, and S is a quorum that the key set 5 or 6 serves. -/
def Serving (O : Calls) (com : Com) (g : Group) (S : List ℕ) : Prop := g.committee = com.hash O ∧ com.Quorum S ∧
  (com.set = 5 ∧ S.length ≤ 40 ∨ com.set = 6 ∧ S.length ≤ 128)
/-- C1 for a block. -/
def Admits (O : Calls) (j : Job) (com : Com) (g : Group) : Prop :=
  j.title = g.title ∧ j.committee = g.committee ∧ j.attempts = 238 ∧ Serving O com g j.signers
/-- The key set fixes the parameter set. -/
def sizeOf (com : Com) : Size := if com.set = 5 then .small else .large

/-! ## The rounds -/
variable [set : Grade]
/-- What the program leaves: the holder's shares in the model's form, and the attempts that are not void. -/
abbrev BlockKept := Fetched × List Slot
/-- The program on toss 1, on a party's shares of fresh values and products with the flag of the least party, or on none at
the coordinator, and on the opened products. -/
abbrev BlockRun (ω : Type) := MoulinUnaided.Wire.Coin → Option (List Fp × List Fp × Bool) → List Fp → Steps (BlockKept × ω)
/-- The round whose reply the session awaits. Toss 1 is kept from its opening until the program starts. -/
inductive Phase (ω : Type)
  | nonces | upload | key | products (t : MoulinUnaided.Wire.Coin) | program (next : List Fp → Steps (BlockKept × ω))
  | final (r : ℕ) (kept : BlockKept) (w : ω) | load (kept : BlockKept) | commit (k : Checking) (b : Batch)
  | «open» (k : Checking) (commits : Landed) (b : Batch)
/-- The parts of the task, the key with its key file, and the party's stored shares. -/
structure Blocking (ε ω : Type) where
  (task : List Bytes) (pk : PK) (keyFile : Bytes) (sh : Auth) (sq : Vec 5 Fq) (coins : Coins) (prep : MoulinUnaided.Wire.Prep ε)
  phase : Phase ω
  ready : Option Batch

variable {ε ω : Type} (O : Calls) (E : Engine ε ω) (run : BlockRun ω)
namespace Blocking
variable (ch : Chan) (s : Blocking ε ω) (l : Landed)
/-- The shares after the final check, with the pads of the nonces and of s₁ and the dithers drawn on the digest. -/
def loadedShares (kept : BlockKept) : Except Abort Fetched := do
  let lw := ch.parties.lw O
  let z := List.ofFn (ch.zero O "nonce-pad" [ch.dg, lw] P (2816 * kept.2.length))
  let dk ← (if kept.2 = [] then pure [] else due (s.coins.key .dither))
  let f (d j : ℕ) := O.prf dk (purpose "draw") [ascii "dither", le 2 (4 * d + j), ch.dg]
  pure { kept.1 with
    pads := (fun a => let x := z.drop (2816 * kept.2.idxOf a); (chunk 1280 x 0, chunk 1536 (x.drop 1280) 0),
      ch.zero O "share" [ch.dg, lw] q 1280)
    dithers := fun a => (fun i => wideDraw (rowOf set.size).d₁ (f (2 * a)) i, fun i => wideDraw (rowOf set.size).d₂ (f (2 * a + 1)) i) }
/-- The loading round. -/
def load (kept : BlockKept) : Except Abort (Round × Blocking ε ω) := do
  let fs := [MoulinUnaided.Wire.Field.values (5895 + 768 * kept.2.length)]
  if ch.party then
    let me ← s.loadedShares O ch kept
    let v := me.batch.first (ch.parties.weight Fp ch.place • s.sh) fun a => packed s.pk.A (me.lifted (ch.place = 0) a)
    let x := List.ofFn (authValues (v .load)) ++ kept.2.flatMap fun a => List.ofFn (v .dw a)
    pure (⟨fs, [packMod (ch.pad O "load" [ch.dg, ch.parties.lw O] x)]⟩,
      { s with coins := s.coins.erase .dither, phase := .load (me, kept.2) })
  else pure (withFirst fs [], { s with phase := .load kept })
def final (r : ℕ) (kept : BlockKept) (w : ω) : Except Abort (Round × Blocking ε ω) :=
  if r = 5 then s.load O ch kept else do
    let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
    pure (round, { s with prep := p, coins := c, phase := .final r kept w })
/-- The program's next round, or the start of the final check. -/
def proceed : Steps (BlockKept × ω) → Except Abort (Round × Blocking ε ω)
  | .round x next => pure (MoulinUnaided.Wire.Prep.opening O ch x, { s with phase := .program next })
  | .done b => do let (kept, w) ← b; s.final O E ch l 0 kept w
/-- The attempts on the returned sums, and the check on the loaded key. -/
def checkKey (kept : BlockKept) : Except Abort (Round × Blocking ε ω) := do
  let sums := l.values P 0; let D := authOf sums; let me := kept.1; let first : Bool := ch.party ∧ ch.place = 0
  let item (a : Slot) : Item :=
    ⟨chunk 768 (sums.drop 5895) (kept.2.idxOf a), liftVec set.size.lift₁ (me.pub a).1 0, me.attempt first s.pk.A a⟩
  let (k, round) ← Checking.start O ch "load-commit" "load-open" (if ch.party then some (s.coins, me.batch.check D) else none)
  let b : Batch := ⟨⟨ch.party, first, set.size, s.pk, D.1, ch.parties.weight Fq ch.place • s.sq + me.pads.2⟩,
    { ch with task := none, next := 1 },
    (List.range 238).map fun i => (kept.2.find? (·.val = i)).map item, s.keyFile⟩
  pure (round, { s with coins := s.coins.erase .check, phase := .commit k b })
/-- The rounds before the last. Signers and the coordinator open toss 1 (C5) before round 3. -/
def next : Except Abort (Round × Blocking ε ω) := match s.phase with
  | .nonces => do
    let s := { s with phase := .upload }; let round := Batching.opening E ch .upload [commitments 3 .signers .signers]
    if ch.party then
      let c ← s.coins.derive O ch.sid
      let (p, d) ← s.prep.upload O E ch c 3
      pure (round d, { s with coins := c, prep := p })
    else pure (round [], s)
  | .upload => do
    let p := { s.prep with listed := some (l, 0) }
    let (p, d) ← if ch.party then p.key O E ch s.coins l 1 else pure (p, [])
    pure (Batching.opening E ch .jointKey [tossing' 1 .signers .signers] d, { s with prep := p, phase := .key })
  | .key => do
    let t ← s.prep.coin O ch l 1
    let (p, d) ← if ch.party then s.prep.multiply O E ch s.coins l else pure (s.prep, [])
    pure (Batching.opening E ch .multiply [] d, { s with prep := p, phase := .products t })
  | .products t => do
    let p ← s.prep.takeProducts E ch l 0
    let mine := if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none
    { s with prep := { p with products := [] } }.proceed O E ch l (run t mine (l.values P 0))
  | .program next => s.proceed O E ch l (next (l.values P 0))
  | .final r kept w => s.final O E ch l (r + 1) kept w
  | .load kept => s.checkKey O ch l kept
  | .commit k b => pure (k.open ⟨[], []⟩, { s with phase := .open k l b })
  | .open .. => .error .OutOfTurn
end Blocking
/-- The session. The first reply fixes sid on the task of the kind 5. Both roles end with the ready block, on the digest
after the check. -/
def blocking : Session (Blocking ε ω) Batch Batch where
  step ch s l := match s.phase with
    | .open k commits b => do
      k.settle O ch.sid commits l
      pure (.done, ch, { s with ready := some { b with ch := { ch with task := none, next := 1 } } })
    | phase => do
      let ch := if phase matches .nonces then { ch with task := some s.task }.absorb O l else ch
      let (r, s) ← s.next O E run ch l; pure (.round r, ch, s)
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := due s.ready
  atCoordinator s := due s.ready

def Blocking.new (j : Job) (com : Com) (g : Group) (sh : Auth) (sq : Vec 5 Fq) (c : Coins) : Blocking ε ω :=
  ⟨parts j, g.pk, g.keyFile O com.order, sh, sq, c, .start, .nonces, none⟩
/-- A signer starts on the task y with a fresh string. ready says that the reference string in hand serves the task. -/
def Blocking.party (ready : Job → Prop) (id : Identity) (s : Share) (y fresh : Bytes) : Except Abort (MoulinUnaided.Wire.Party (Blocking ε ω) × Bytes) := do
  let j ← admit y; let c : Coins := ⟨id.hk, fresh, fun _ => none⟩
  check .Task (Admits O j s.com s.group)
  let ch := j.channel 0 (← j.place s.index) (s.keyFor j.signers) true s.group.seed
  check .Task ((← s.com.place id.pub) + 1 = s.index)
  check .Task (ready j)
  begin O ch (.new O j s.com s.group s.sh s.sq c) ⟨nonces .signers, [← c.nonce O (parts j)]⟩
/-- The coordinator opens a block, and gives the task. -/
def Blocking.coordinator (com : Com) (g : Group) (S : List ℕ) : Except Abort (Coordinator (Blocking ε ω) × Bytes) := do
  let j : Job := ⟨2, 238, g.committee, S, g.title, []⟩
  check .Task (Admits O j com g)
  pure (opens (j.channel 0 0 (fun _ => []) false g.seed) (.new O j com g 0 0 .empty) (nonces .signers), encode (parts j))
end Refine.MoulinBlock
