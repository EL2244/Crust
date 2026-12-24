import Rep3.Spec.Party
import Rep3.Spec.Worlds
/-!
# The simulator for the three-party protocol

It follows the branch that the box has opened (until the box runs, that of all zeros), and runs the two honest parties in step, on zero
inputs and a hidden stream of its own, with zeros for the messages that the corrupt party has not sent yet. This is like the completed run
of the paper's Step 4. From it, it reads off what each honest party sends to the corrupt one and which messages it accepts.
In an opening it replaces the hidden share, so that the output of the box is revealed (`forced`).

A reader has to check only that it is efficient. As written it starts afresh for every message, and derives a seed again for every bit of
a stream. With these values stored, it costs about as much as two honest parties on the longest branch.

The corrupt party is `c`, so that `R = c + 1` and `L = c + 2`.
-/
namespace Faest.Rep3.Three
open List (range)

/-- The branch on which these bits are opened. -/
def follow : Listing → Bits → List Instr
  | .done, _ => []
  | .step i next, opened => i :: follow (next (fit i.opens.length opened)) (opened.drop i.opens.length)

def Choice.path (C : Choice) (inputs : Party → Nat) (opened : Bits) : List Op := C.settings.path inputs (follow C.listing opened)

/-- Step `r`, or one without messages after the end. -/
def opAt (path : List Op) (r : Nat) : Op := path.getD r (.load [])

/-- What step `r` reads from `σ = σ_j`. -/
def block (path : List Op) (j : Party) (σ : Stream) (r : Nat) : Use → Bits := (opAt path r).draw j σ (bitsRead (path.take r) j)

/-- The length of the message from `i` to `j`, if there is one. -/
def Op.size (op : Op) (i j : Party) : Option Nat := if j = i + 2 then op.sizeToPrev i else if j = i + 1 then op.sizeToNext i else none

/-- The message for step `r` in a queue from `i` to `j`. It is `[]` if the step has none. -/
def incoming (path : List Op) (i j : Party) (queue : List Bits) (r : Nat) : Option Bits :=
  if ((opAt path r).size i j).isSome then queue[(path.take r).countP fun op => (op.size i j).isSome]? else some []

/-- The part of the output `out` of party `i` that step `r` reveals. -/
def target (path : List Op) (i : Party) (out : Result) (r : Nat) : Bits :=
  let size (op : Op) := (op.shows i).getD 0
  let earlier : Result := (path.take r).foldl (fun o op => op.record (fit (size op) []) o) ([], [])
  fit (size (opAt path r)) (if opAt path r matches .opening true _ then out.1.drop earlier.1.length else out.2.drop earlier.2.length)

/-- What an honest party sends to the corrupt one in a step, and its test on the message that it gets from it. -/
structure Line where
  message : Bits
  accepts : Bits → Bool

/-- The completed run. -/
structure Full where
  (c fixed : Party)
  path : List Op
  /-- what each step reads from each stream -/
  blocks : Party → Nat → Use → Bits
  input : Party → Bits
  /-- what the corrupt party sends to each party in each step -/
  got : Party → Nat → Bits
  /-- what the box has told the simulator -/
  out : Result

namespace Full
variable (F : Full)

abbrev op (r : Nat) : Op := opAt F.path r
def hand (r : Nat) (j : Party) (s : Share) : Hand := ⟨s, j, F.fixed, F.blocks j r⟩
def leftOf (r : Nat) (s : Share × Share) : Me := ⟨F.hand r (F.c + 2) s.1, F.hand r F.c s.2, F.input (F.c + 2)⟩
def rightOf (r : Nat) (s : Share × Share) : Me := ⟨F.hand r (F.c + 1) s.1, F.hand r (F.c + 2) s.2, F.input (F.c + 1)⟩

/-- The shares of `L` and `R` before each step. In a reveal, `R` is given the nominal share and pad. -/
def shares : Nat → (Share × Share) × (Share × Share)
  | 0 => (({}, {}), ({}, {}))
  | r + 1 =>
    let s := shares r
    let L := F.leftOf r s.1
    let R := F.rightOf r s.2
    let op := F.op r
    (L.update op (R.toNext op) (F.got (F.c + 2) r),
     R.update op (if (op.shows (F.c + 1)).isSome then Me.toNext ⟨L.nxt, R.own, []⟩ op else F.got (F.c + 1) r) (L.toPrev op))

def left (r : Nat) : Me := F.leftOf r (F.shares r).1
def right (r : Nat) : Me := F.rightOf r (F.shares r).2
/-- The corrupt party with its nominal shares. -/
def nominal (r : Nat) : Me := ⟨(F.left r).nxt, (F.right r).own, []⟩

/-- The corrupt party has not equivocated before step `r`. -/
def agreed (r : Nat) : Bool := (range r).all fun s =>
  match F.op s with | .layer ps _ => F.got (F.c + 1) s = maskedPart ps (F.got (F.c + 2) s) | _ => true

/-- Nobody reaches step V5 after an equivocation or a stop in step V1. -/
def dead (r : Nat) : Bool := match F.op r with | .verify p => !F.agreed r || p.stops ((F.left r).own.tosses 0) | _ => false

/-- The hidden share that makes an opening reveal the output of the box. -/
def forced (r : Nat) : Bits := target F.path F.c F.out r ⊻ (F.nominal r).own.secret F.c (F.op r) ⊻ (F.nominal r).nxt.secret F.c (F.op r)

def leftLine (r : Nat) : Line where
  message := if F.op r matches .opening .. then F.forced r ++ (F.left r).own.drawn .pad else (F.left r).toNext (F.op r)
  accepts m := (F.left r).accepts (F.op r) ((F.right r).toNext (F.op r)) m

/-- `R` tests a reveal as in the paper's Step 1. -/
def rightLine (r : Nat) : Line where
  message := if F.op r matches .opening .. then (F.right r).own.tag ((F.right r).nxt.drawn .pad) (F.forced r) else (F.right r).toPrev (F.op r)
  accepts m := (((F.op r).shows (F.c + 1)).isNone || F.agreed r && m = (F.nominal r).toNext (F.op r)) &&
    (F.right r).passes (F.op r) m ((F.left r).toPrev (F.op r))

def line (i : Party) (r : Nat) : Line :=
  if F.dead r then ⟨[], fun _ => false⟩ else if i = F.c + 2 then F.leftLine r else F.rightLine r

end Full

/-- `sent i` are the messages of the corrupt party to `i` after the set-up. -/
def Choice.full (C : Choice) (inputs : Party → Nat) (c : Party) (σ : Party → Stream) (input : Party → Bits) (sent : Party → List Bits)
    (out : Result) : Full :=
  let path := C.path inputs out.1
  { c, fixed := C.settings.fixed, path, input, out
    blocks j := block path j (σ j)
    got i r := fit (((opAt path r).size c i).getD 0) ((incoming path c i (sent i) r).getD []) }

/-- If nobody is corrupt, only the stops in step V1 matter. -/
def honestLine (path : List Op) (σ : Party → Stream) (r : Nat) : Line :=
  let share j := block path j (σ j) r .main
  ⟨[], fun _ => match opAt path r with | .toss p 0 => !p.stops (element (share 0 ⊻ share 1 ⊻ share 2)) | _ => true⟩

/-- A party that follows its lines from step `r` on. What it sends to an honest party only has the right length. -/
def scripted (corrupt : Option Party) (i : Party) (line : Nat → Line) : List Op → (r : Nat) → Proc Result
  | [], _ => .done ([], [])
  | op :: ops, r =>
    op.round i (fit ((op.sizeToPrev i).getD 0) (line r).message) (fit ((op.sizeToNext i).getD 0) (line r).message) fun a b =>
      if (line r).accepts (if corrupt = some (i + 2) then a else b) then scripted corrupt i line ops (r + 1) else .stop

/-! ## The set-up -/

/-- The messages of the corrupt party to `j`. The first two belong to the set-up. -/
def queue (h : List Action) (j : Party) : List Bits := h.filterMap fun | .send i m => if i = j then some m else none | _ => none

def streamsAfter (E : Setting) (σ : Stream) (h : List Action) (j : Party) : Stream :=
  let string (i to : Party) (honest : Seed) : Seed := if E.corrupt = some i then ofBits 256 ((queue h to).getD 0 []) else honest
  E.streams σ j (string j (j + 2) (E.fresh j).1 ^^^ string (j + 2) j (E.fresh (j + 2)).2)

/-- The honest parties run the set-up, and then `body`. -/
def play (E : Setting) (body : Party → Proc Result) (h : List Action) : View Result :=
  (netAfter E.corrupt (fun i => Protocol.start (fun i _ _ _ _ => body i) E.expand (E.fresh i) i) h).view E.corrupt

/-- The input `x_c + x_{c+1}` of the corrupt party, from `σ_{c+1}` and its first message to `L`. -/
def extract (size : Nat) (σ : Stream) (toLeft : List Bits) : Bits := fit size (toLeft.getD 0 []) ⊻ (range size).map σ

def simulator (inputs : Party → Nat) (choice : Bits → Choice) (E : Setting) (σ : Stream) : Simulator where
  supply h := E.corrupt.elim (some []) fun c =>
    let toLeft := (queue h (c + 2)).drop 2
    if queue h (c + 1) ≠ [] ∧ (inputs c = 0 ∨ toLeft ≠ []) then some (extract (inputs c) (streamsAfter E σ h (c + 1)) toLeft) else none
  view h out :=
    let out := out.getD ([], [])
    let C := choice ((joined h E.hidden).getD ([], [])).1
    let path := C.path inputs out.1
    let line (i : Party) := E.corrupt.elim (honestLine path (streamsAfter E σ h)) fun c =>
      (C.full inputs c (streamsAfter E σ h) (fun _ => []) (fun j => (queue h j).drop 2) out).line i
    let v := play E (fun i => scripted E.corrupt i (line i) path 0) h
    ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩

end Faest.Rep3.Three
