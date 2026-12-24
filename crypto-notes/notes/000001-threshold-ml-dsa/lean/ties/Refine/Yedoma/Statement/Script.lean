import Refine.Yedoma.Statement.Facts
import Refine.Yedoma.Statement.Count
import Refine.Yedoma.Statement.Engine
import Fips204.Statement.Model
import Refine.Mldsa.Statement.Samplers
import Rust.YedomaEngine.Funs.Sign
/-! # The program after the message

The run of a signature in specs/yedoma.md. Parties and coordinator grow one program round by round, from the public replies y. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms Abort)
open _root_.seed_engine.program (Wire Public Early Check Ring Dot)
open Refine.SeedEngine (Matches Words64 bit)
open _root_.ExactSeeds (Chal)
open Common (Bytes Vec Fq q)

/-! ## Vectors and the challenge -/
/-- A list as a vector of residues, and back. -/
def vector (m n : ℕ) (l : List ℕ) : Vec n (ZMod m) := fun k => (l.getD k.val 0 : ℕ)
def values {m n : ℕ} (v : Vec n (ZMod m)) : List ℕ := List.ofFn fun k => (v k).val
/-- The challenge that 256 residues hold. -/
def chal (c : List ℕ) : Chal := fun k => ((c.getD k.val 0 : ℕ) : Fq).valMinAbs
def Ball (c : List ℕ) : Prop := Residues q 256 c ∧ (∀ k, (chal c k).natAbs ≤ 1) ∧ ∑ k, (chal c k).natAbs ≤ 49
/-- The commitment hash, the residues that SampleInBall gives on 256 bytes, and whether these bytes suffice. -/
def commit (mu : Bytes) (w1 : List ℕ) : Bytes := Common.take 48 (Fips204.real.out (mu ++ Common.w1Encode (vector 16 6 w1)))
def ball (ct : Bytes) : List ℕ := (Fips204.toRq (Mldsa.ballLoop Fips204.real Mldsa.used 49 ct).1).toList.map ZMod.val
def Whole (ct : Bytes) : Prop := (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used ct).isSome
/-- c t₀. -/
def hintShifts (t c : List ℕ) : Vec 6 ℤ := Common.scale (chal c) (Common.low (vector q 6 t))

/-! ## The state -/
/-- What a party gives for a vector. The first number is the attempt, except in band, which names none. -/
inductive Want
  | top (a slot first count : ℕ) | shifts (a part slot : ℕ) | inner (a part slot : ℕ) | outer (a part slot : ℕ) | masks (a part slot : ℕ)
  | mark (a part side : ℕ) | low (a slot first count : ℕ) | band (first count : ℕ) | release (a slot first count : ℕ)
/-- The step that is sent next or was sent last. A side is 0 for the low part and 1 for K and F. -/
inductive Stage | top | fetch (side : ℕ) | shift (side : ℕ) | mark (side : ℕ) | check (number : ℕ) | low | band | release
  deriving DecidableEq
abbrev Product := Side Wire × Side Wire × Sizes
/-- The places of one part, slot by slot of the engine, the replies v of Shift by slot of the test, and the reply of Mark. -/
structure Places where
  (fetch : List Product) (fetched : List Wire) (early : List Early) (shift : List Public) (v : List ℕ) (mark : Option Public)
structure Try where
  (facts : Facts) (top : List Public) (w1 : List ℕ) (cTilde : Bytes) (c : List ℕ) (parts : List Places) (alive : Bool)
instance : Inhabited Places := ⟨⟨[], [], [], [], [], none⟩⟩
instance : Inhabited Try := ⟨⟨⟨Array.repeat _ 0#u8, [], [], (0, 0)⟩, [], [], [], [], [], false⟩⟩
variable [X : Engine]
structure Script where
  (program : X.Program) (p : Profile) (limits : rule.Limits) (online : U32) (mu : Bytes) (gates done : ℕ) (check : Option Check)
  (stage : Stage) (tries : List Try) (current begun : ℕ) (pieces : List Public) (v : List ℕ) (shifts : List ℤ) (count : Tally)
  (wants : List (Wire × Want)) (spend : List ℕ) (spendGate : Bool)
/-- The next round, on a longer plan if there is one; the close of the run; or its end after Release. -/
inductive Flow | send (plan : Option X.Plan) | close | released

def Want.of : sign.Want → Want
  | .Top a b c d => .top a.val b.val c.val d.val
  | .Shifts a b c => .shifts a.val b.val c.val
  | .Inner a b c => .inner a.val b.val c.val
  | .Outer a b c => .outer a.val b.val c.val
  | .Masks a b c => .masks a.val b.val c.val
  | .Mark a b c => .mark a.val b.val c.val
  | .Low a b c d => .low a.val b.val c.val d.val
  | .Band a b => .band a.val b.val
  | .Release a b c d => .release a.val b.val c.val d.val
def Stage.of : sign.Stage → Stage
  | .Top => .top | .Fetch k => .fetch k.val | .Shift k => .shift k.val | .Mark k => .mark k.val | .Check k => .check k.val
  | .Low => .low | .Band => .band | .Release => .release
def product (d : Dot) : Product := (⟨d.left.wire, d.left.start.val, d.left.row.val, d.left.step.val⟩,
  ⟨d.right.wire, d.right.start.val, d.right.row.val, d.right.step.val⟩, ⟨d.outer.val, d.rows.val, d.cols.val, d.inner.val⟩)
def Places.of (x : sign.Places) : Places := ⟨x.fetch.val.map product, x.fetched.val, x.early.val, x.shift.val, nats x.v.val, x.mark⟩
def Try.of (x : sign.Try) : Try :=
  ⟨.of x.facts, x.top.val, flat x.w1.val, bytes x.c_tilde.val, nats x.c.val, x.parts.val.map .of, x.alive⟩
def Script.of (x : sign.Script) : Script := ⟨x.program, .of x.p, x.limits, x.online, bytes x.mu.val, x.gates.val, x.done.val, x.check,
  .of x.stage, x.tries.val.map .of, x.current.val, x.begun.val, x.pieces.val, nats x.v.val, ints x.shifts.val, .of x.count,
  x.wants.val.map fun w => (w.1, .of w.2), nats x.spend.val, x.spend_gate⟩
def Flow.of : sign.Flow → Flow
  | .Send P => .send P
  | .Close => .close
  | .Released => .released

/-! ## The steps -/
namespace Script
abbrev Grows := Does Script
/-- A call on the program. -/
def on {α : Type} (x : Build.Makes α) : Grows α := fun s => (x s.program).map fun a => (a.1, { s with program := a.2 })
def reply {α : Type} (x : Option α) : Grows α := fun s => x.map (·, s)
/-- The rules under which tests leave rows and checks out. -/
def tagged (i : ℕ) : Grows Unit := on (Build.tag ⟨.ofNat _ (2 ^ i)⟩)
def attempt (a : ℕ) : Grows Try := do entry (← get).tries a
def places (a part : ℕ) : Grows Places := do entry (← attempt a).parts part
def setTry (a : ℕ) (t : Try) : Grows Unit := modify fun s => { s with tries := s.tries.set a t }
/-- Changes the places of a part, whose lists stay under the cap. -/
def edit (a part : ℕ) (f : Places → Places) : Grows Unit := do
  let t ← attempt a
  let x := f (← places a part)
  need (x.fetch.length < lanes ∧ x.fetched.length < lanes ∧ x.early.length < lanes ∧ x.shift.length < lanes)
  setTry a { t with parts := t.parts.set part x }
/-- A vector that each party gives before its next message. -/
def want (ring : Ring) (n : ℕ) (what : Want) : Grows Wire := do
  let w ← on (Build.given ring n (← get).done)
  need ((← get).wants.length < lanes)
  modify fun s => { s with wants := s.wants ++ [(w, what)] }
  pure w
def plain (w : Wire) (row : ℕ) : Side Wire := ⟨w, 0, row, 1⟩
/-- The pairs of a living attempt and a part of this side. -/
def living (s : Script) (side : ℕ) : List (ℕ × ℕ) :=
  ((List.range s.tries.length).filter (s.tries[·]!.alive)).flatMap fun a => if side = 1 then [(a, 1), (a, 2)] else [(a, side)]
def single (s : Script) : Prop := s.tries.length = 1

/-- The slot, the first lane, the count and the senders of piece i of Top. -/
def piece (s : Script) (i pieces : ℕ) (approvers : U32) : ℕ × ℕ × ℕ × U32 :=
  let n := 4 * (s.p.top (i % s.p.slots)).2
  if s.p.slots < pieces then (0, cut n i pieces, cut n (i + 1) pieces - cut n i pieces, panel s.online i (s.p.f + 1))
  else (i, 0, n, if s.p.fixed ∧ ¬ s.p.approval ∧ ¬ s.p.Sealed then approvers else s.online)
/-- Top on the next attempt. -/
def openTop (approvers : U32) (x : Facts) : Grows Unit := do
  let s ← get
  let a := s.tries.length
  let pieces := if s.p.approval ∧ s.p.slots = 1 then s.p.t else s.p.slots
  on (Build.named a 6)
  on (Build.pack (1 < s.p.slots))
  let top ← (List.range pieces).mapM fun i => do
    let (slot, first, n, senders) := s.piece i pieces approvers
    on (Build.turnTo slot)
    let w ← want .Bit n (.top a slot first n)
    on (Build.open [] (some w) senders 0)
  on (Build.pack false)
  tagged 47
  modify fun s => { s with tries := s.tries ++ [⟨x, top, .replicate 1536 0, .replicate 64 0, .replicate 256 0, .replicate 3 default, true⟩] }
/-- Under a sealed profile all online parties are the guards. -/
def guarded : Grows Unit := do let s ← get; if s.p.Sealed then on (Build.guard s.online false)
/-- The program up to Top. -/
def new (p : Profile) (t : keys.Terms) (online approvers : U32) (mu : Bytes) (gates : ℕ) (facts : List Facts) (limits : rule.Limits) :
    Option (Except Abort (Script × X.Plan)) := do
  let c ← Build.run t online p.fixed (!p.flat)
  let (plan, s) ← (do guarded; facts.forM (openTop approvers); on Build.grow : Grows _)
    ⟨c, p, limits, online, mu, gates, 0, none, .top, [], 0, 0, [], [], [], .closed, [], [], false⟩
  pure (plan.map (s, ·))

variable (y : Replies)
/-- Writes reply number i of Top into w₁: lane l holds digit l / places of place first + l mod places. -/
def readPiece (p : Profile) (top : List Public) (w1 : List ℕ) (i : ℕ) : Option (List ℕ) := do
  let pieces := top.length / p.slots
  let (first, n) := p.top (i % p.slots)
  let (a, b) := (cut (4 * n) (i % pieces) pieces, cut (4 * n) (i % pieces + 1) pieces)
  let l ← y.bits (← top[i]?)
  if b - a ≤ 64 * l.length then
    pure ((List.range (b - a)).foldl (init := w1) fun w k =>
      w.set (first + (a + k) % n) (w[first + (a + k) % n]! ||| (bit l k).toNat <<< ((a + k) / n)))
  else none
/-- Reads w₁ and forms each challenge. False if SampleInBall runs out of bytes. -/
def hash : Grows Bool := do
  let s ← get
  (List.range s.tries.length).foldlM (init := true) fun whole a => do
    let t ← attempt a
    need (s.p.slots ≤ t.top.length ∧ t.top.length ≤ 32)
    let w1 ← reply ((List.range t.top.length).foldlM (readPiece y s.p t.top) t.w1)
    need (∀ x ∈ w1, x < 16)
    let ct := commit s.mu w1
    setTry a { t with w1, cTilde := ct ++ .replicate 16 0, c := ball ct }
    pure (whole && Whole ct)
/-- The vectors of Fetch on a part, and its places if keep is set. -/
def fetch (a part : ℕ) (keep : Bool) : Grows Unit := do
  let s ← get
  let k := partShape part
  on (Build.named a part)
  (List.range s.p.slots).forM fun r => do
    let cols := ((← attempt a).facts.heldIn s.p part r).length
    need (part < 3)
    on (Build.turnTo r)
    let e ← want .Short k.places (.shifts a part r)
    let b ← want .Short (cols * 2 ^ k.inner) (.inner a part r)
    let d : Product := (plain e (2 ^ k.inner), plain b (2 ^ k.inner), ⟨1, k.rows, cols, 2 ^ k.inner⟩)
    edit a part fun x => { x with fetch := x.fetch ++ [d] }
    if keep then do
      let w ← on (Build.keepDot d.1 d.2.1 d.2.2 s.online s.done)
      edit a part fun x => { x with fetched := x.fetched ++ [w] }
  tagged 44
/-- Shift on a part, on the vectors of Fetch or, among 3f + 1, ahead of them. -/
def shift (a part : ℕ) : Grows Unit := do
  let s ← get
  if s.p.flat then fetch a part false
  on (Build.named a 6)
  (List.range s.p.slots).forM fun r => do
    let (e, b, z) ← entry (← places a part).fetch r
    on (Build.turnTo r)
    let left ← want .Short (z.rows * z.cols) (.outer a part r)
    let zeta ← want .Short z.cols (.masks a part r)
    if s.p.flat then do
      let (early, v) ← on (Build.early (plain left 0) e b z zeta (s.done + 1))
      edit a part fun x => { x with early := x.early ++ [early], shift := x.shift ++ [v] }
    else do
      let kept ← entry (← places a part).fetched r
      let v ← on (Build.openDot (plain left 0) (plain kept 0) ⟨z.cols, 1, 1, z.rows⟩ zeta s.online s.done)
      edit a part fun x => { x with shift := x.shift ++ [v] }
  tagged 45
/-- Fetch after Shift, among 3f + 1. -/
def afterwards (side : ℕ) : Grows Unit := do
  let s ← get
  on (Build.pack (1 < s.p.slots))
  (s.living side).forM fun (a, part) => do
    on (Build.named a part)
    (List.range s.p.slots).forM fun r => do
      on (Build.turnTo r)
      let w ← on (Build.lateKeep (← entry (← places a part).early r) s.done)
      edit a part fun x => { x with fetched := x.fetched ++ [w] }
  on (Build.pack false)
  tagged 44
/-- v by slot of the test, from the replies of Shift. -/
def shifted (p : Profile) (x : Facts) (part : ℕ) (shift : List Public) : Option (List ℕ) :=
  shift.zipIdx.foldlM (init := .replicate (partShape part).slots 0) fun v (u, r) => do
    let l ← y.residues 1021 u
    let held := x.heldIn p part r
    if held.length ≤ l.length then pure ((held.zip l).foldl (fun v e => v.set e.1 e.2) v) else none
def mark (a part : ℕ) : Grows Unit := do
  let s ← get
  let x := (← attempt a).facts
  let n := (partShape part).slots
  let v ← reply (shifted y s.p x part (← places a part).shift)
  edit a part ({ · with v })
  on (Build.named a 6)
  on (Build.turnTo (← entry x.bits part))
  let left ← want .Bit (3 * n) (.mark a part 0)
  let right ← want .Bit (3 * n) (.mark a part 1)
  let linear ← want .Bit n (.mark a part 2)
  let u ← on (Build.openDot (plain left 0) (plain right 0) ⟨n, 1, 1, 3⟩ linear s.online s.done)
  edit a part ({ · with mark := some u })
  tagged 46
/-- The first word of the reply of Mark, or zero if there is none. -/
def marksOf (x : Places) : Option U64 := x.mark.elim (some 0#u64) fun u => (y.bits u).bind (·[0]?)
/-- Leaves out the attempts with a mark on this side, and tells whether one is left. -/
def filter (side : ℕ) : Grows Bool := do
  ((← get).living side).forM fun (a, part) => do
    let w ← reply (marksOf y (← places a part))
    let t ← attempt a
    setTry a { t with alive := t.alive && w = 0#u64 }
  pure ((← get).living 0 ≠ [])
/-- A check on the rows of the present attempt. -/
def checks (number : ℕ) : Grows Unit := do
  let s ← get
  need (1 ≤ number ∧ number ≤ 3)
  on (Build.named s.current (2 + number))
  let c ← on (Build.check s.done)
  modify ({ · with check := some c })
  tagged (47 + number)
/-- Check 1 on the first living attempt. False if there is none, or no gate for it. -/
def begin : Grows Bool := do
  let s ← get
  match s.living 0 with
  | (a, _) :: _ => if s.begun = s.gates then pure false else do
      need (s.begun < lanes)
      set { s with current := a, begun := s.begun + 1 }
      checks 1
      pure true
  | [] => pure false
/-- The round of the Verdict of the last check. -/
def due : Grows (Option ℕ) := do (← get).check.mapM fun c => on (Build.verdict c)
/-- Opens a vector modulo q in pieces, each by a panel in turn. -/
def opens (stage : Stage) (total : ℕ) : Grows Unit := do
  let s ← get
  let slots ← if stage = .band then pure [0] else (·.facts.slots) <$> attempt s.current
  need (total < lanes)
  on (Build.named s.current 6)
  modify ({ · with pieces := [] })
  (List.range s.p.t).forM fun i => do
    let first := cut total i s.p.t
    let n := cut total (i + 1) s.p.t - first
    let parts ← slots.foldlM (init := []) fun out r => do
      on (Build.turnTo r)
      if n = 0 then pure out else (out ++ [·]) <$> want .Residue n (match stage with
        | .low => .low s.current r first n | .band => .band first n | _ => .release s.current r first n)
    on (Build.turnTo 0)
    if parts ≠ [] then do
      let senders := panel s.online i (s.p.f + 1)
      let u ← on (if parts.length = 1 then Build.open [] parts.head? senders s.done else Build.openParts parts senders s.done)
      modify fun s => { s with pieces := s.pieces ++ [u] }
  on (Build.tag 0#u64)
  modify ({ · with stage })
/-- The values of the pieces. -/
def opened (s : Script) : Option (List ℕ) := if s.pieces.length ≤ 32 then List.flatten <$> s.pieces.mapM (y.residues q) else none
/-- The word that seals new places goes on or off, if the profile is sealed, flat and fixed. -/
def sealLow (b : Bool) : Grows Unit := do let s ← get; if s.p.Sealed ∧ s.p.flat ∧ s.p.fixed then on (Build.seal b)
/-- The step after a check, once its Verdict is answered. -/
def after (number : ℕ) : Grows Unit := do
  modify ({ · with stage := .check number })
  let s ← get
  if ∃ v ∈ ← due, s.done < v then pure () else if number = 1 then do
    modify ({ · with spendGate := true })
    sealLow true
    opens .low 1536
    sealLow false
    if s.p.flat ∧ s.single then afterwards 1
  else match s.count, number with
    | .band _ doubt, 2 => opens .band doubt.length
    | _, _ => opens .release 1280
/-- After Low (check 2) or Band (check 3): the next check if the attempt goes on, and else the next attempt. -/
def counted (goes : Prop) (number : ℕ) : Grows Bool :=
  if goes then do checks number; after number; pure true else do
    let a := (← get).current
    setTry a { ← attempt a with alive := false }
    let more ← begin
    if more then after 1
    pure more
/-- The first step on a side. It spends the parts K that it reads. -/
def enter (side : ℕ) : Grows Unit := do
  let s ← get
  (s.living side).forM fun (a, part) => do
    if part = 1 then do
      need ((← get).spend.length < lanes)
      modify fun s => { s with spend := s.spend ++ [a] }
    if s.p.flat then shift a part else fetch a part true
  if s.p.flat ∧ side = 1 then afterwards 0
  modify ({ · with stage := if s.p.flat then .shift side else .fetch side })
/-- Mark, with check 1 beside it on side 1 if there is one attempt. -/
def marks (side : ℕ) : Grows Bool := do
  let s ← get
  let beside := side = 1 ∧ s.single
  if ¬ (← if beside ∧ s.p.flat then begin else pure true) then pure false else do
  (s.living side).forM fun (a, part) => mark y a part
  if ¬ (← if beside ∧ ¬ s.p.flat then begin else pure true) then pure false else do
  if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1
  modify ({ · with stage := .mark side })
  pure true
def marked (side : ℕ) : Grows Bool := do
  if ¬ (← filter y (min side 1)) then pure false else if side = 0 then do enter 1; pure true else do
  if ¬ (← if (← get).single then pure true else begin) then pure false else do after 1; pure true
/-- The count on the reply to Low, under the vector t of the key. -/
def tallies (t : List ℕ) : Grows Unit := do
  let s ← get
  let v ← reply (s.opened y)
  let x ← attempt s.current
  need (v.length = 1536 ∧ Ball x.c)
  let e := List.ofFn (hintShifts t x.c)
  set { s with v, shifts := e, count := tally v e x.w1 s.p.range s.limits.hints.val }
/-- The test on the reply to Band. -/
def banded : Grows Prop := do
  let s ← get
  match s.count with
  | .band sure doubt => do
    let x ← attempt s.current
    let m ← reply (s.opened y)
    need (Residues q 1536 s.v ∧ s.shifts.length = 1536 ∧ (∀ i ∈ doubt, i < 1536) ∧ doubt.length ≤ m.length ∧ sure < lanes)
    pure (Banded s.v s.shifts x.w1 sure doubt m s.p.range s.limits.hints.val)
  | _ => pure False
/-- Whether the run goes on, with the places of its next round. -/
def step (t : List ℕ) : Grows Bool := do
  match (← get).stage with
  | .top => do
    let whole ← hash y
    if whole then enter 0
    pure whole
  | .fetch side => do
    ((← get).living side).forM fun (a, part) => shift a part
    modify ({ · with stage := .shift side })
    pure true
  | .shift side => marks y side
  | .mark side => marked y side
  | .check number => do after number; pure true
  | .low => do tallies y t; counted ((← get).count ≠ .closed) 2
  | .band => do counted (← banded y) 3
  | .release => pure false
/-- Whether the next message holds the Verdict of check 1, where this spends the gate. -/
def spends : Grows Bool := do
  let s ← get
  if (s.stage = .mark 1 ∨ s.stage = .check 1) ∧ ¬ (s.p.flat ∧ s.p.fixed) then pure ((← due) = some (s.done + 1)) else pure false
/-- Takes the public values of the reply to the last round. -/
def next (t : List ℕ) : Grows (Except Abort Flow) := do
  modify fun s => { s with done := s.done + 1, wants := [], spend := [], spendGate := false }
  let before ← get
  if before.stage = .release then pure (.ok .released) else if ¬ (← step y t) then pure (.ok .close) else do
  let more ← spends
  modify fun s => { s with spendGate := s.spendGate || more }
  let s ← get
  if s.wants = [] ∧ s.check = before.check then pure (.ok (.send none)) else (·.map (.send ∘ some)) <$> on Build.grow
/-- The profile is valid, some party is online, there are at most 16 attempts, and what all know of them fits. -/
def Plain (s : Script) : Prop := s.p.Valid ∧ 0 < card s.online ∧ s.done < 2 ^ 31 ∧ s.tries.length ≤ 16 ∧ ∀ t ∈ s.tries, t.facts.Fits s.p
end Script

abbrev IsScript (c : sign.Script) (s : Script) : Prop := Script.of c = s
/-- The replies that a party or the coordinator holds. -/
def shownBy {S : Type} (I : sign.Shown S) (x : S) : Replies := .of (I.bits x) (I.residues x)

/-- **The code follows these steps.** -/
def ScriptFollows : Prop := Words64 → ∀ [Engine],
  (∀ (g : key.Group) t (r : sign.Request) (facts : Slice sign.Facts) limits, (Profile.of g.profile).Valid → 0 < card r.online →
    facts.val.length ≤ 16 →
    Tells (sign.Script.new g t r facts limits)
      (Script.new (.of g.profile) t r.online r.approvers (bytes r.mu.val) r.gates.val.length (facts.val.map .of) limits)
      (Matches fun a b => IsScript a.1 b.1 ∧ a.2 = b.2)) ∧
  (∀ r c, shownBy seed_engine.run.Run.Insts.YedomaSignShown r = replies r ∧
    shownBy seed_engine.relay.Relay.Insts.YedomaSignShown c = relayed c) ∧
  ∀ c : sign.Script, (0 < c.begun.val → sign.Script.gate c ⦃ k => k.val = c.begun.val - 1 ⦄) ∧
    ∀ (S : Type) (I : sign.Shown S) (x : S), Tells (sign.Script.opened I c x) ((Script.of c).opened (shownBy I x)) (nats ·.val = ·) ∧
      ∀ g : key.Group, (Script.of c).Plain → Residues q 1536 (flat g.t.val) →
        Follows (sign.Script.next I c g x) (Script.next (shownBy I x) (flat g.t.val) (.of c)) (Matches (Flow.of · = ·)) IsScript

end Refine.Yedoma.Sign
