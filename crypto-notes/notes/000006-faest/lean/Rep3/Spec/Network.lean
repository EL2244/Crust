import Rep3.Spec.Program
/-!
# One instance: three processes, secure channels, and the set-up

The adversary sees the length of a message between honest members and may delay it for ever, but cannot read, change or
reorder it. Indices are modulo 3, so the predecessor of `i` is `i + 2`.
-/
namespace Faest.Rep3
variable {α : Type}

/-- In a round a party first sends, and then waits for all its messages. One that it does not wait for is read as `[]`. -/
inductive Proc (α : Type) where
  | done (a : α)
  | stop
  | round (toPrev toNext : Option Bits) (waitPrev waitNext : Bool) (k : (fromPrev fromNext : Bits) → Proc α)

inductive Status (α : Type) where
  | waiting
  | stopped
  | output (a : α)

structure Trace (α : Type) where
  (toPrev toNext : List Bits)
  status : Status α

/-- The next message of a queue, if the party waits for one, and the rest of the queue. -/
def receive : Bool → List Bits → Option (Bits × List Bits)
  | false, q => some ([], q)
  | true, m :: q => some (m, q)
  | true, [] => none

/-- All that a process has done once it has received these messages. -/
def Proc.run : Proc α → (fromPrev fromNext : List Bits) → Trace α
  | .done a, _, _ => ⟨[], [], .output a⟩
  | .stop, _, _ => ⟨[], [], .stopped⟩
  | .round toPrev toNext waitPrev waitNext k, p, n =>
    let t : Trace α := match receive waitPrev p, receive waitNext n with
      | some (a, p), some (b, n) => (k a b).run p n
      | _, _ => ⟨[], [], .waiting⟩
    ⟨toPrev.toList ++ t.toPrev, toNext.toList ++ t.toNext, t.status⟩

structure Net (α : Type) where
  /-- the process of each honest party that has joined -/
  proc : Party → Option (Proc α) := fun _ => none
  /-- `arrived i j` are the messages from `i` that have reached `j` -/
  arrived : Party → Party → List Bits := fun _ _ => []

/-- All that the adversary and the honest parties' callers have seen. -/
structure View (α : Type) where
  /-- `messages i j` are those that the honest party `i` has sent to `j`, overwritten with zeros if `j` is honest -/
  messages : Party → Party → List Bits
  status : Party → Status α

namespace Net
variable (N : Net α) (corrupt : Option Party)

def trace (i : Party) : Trace α := (N.proc i).elim ⟨[], [], .waiting⟩ (·.run (N.arrived (i + 2) i) (N.arrived (i + 1) i))

def sent (i j : Party) : List Bits := if j = i + 2 then (N.trace i).toPrev else if j = i + 1 then (N.trace i).toNext else []

def push (i j : Party) (m : Bits) : Net α :=
  { N with arrived := fun i' j' => if i' = i ∧ j' = j then N.arrived i j ++ [m] else N.arrived i' j' }

/-- An honest party joins, at most once. -/
def join (i : Party) (p : Proc α) : Net α :=
  { N with proc := fun j => if j = i ∧ corrupt ≠ some i then (N.proc i).or (some p) else N.proc j }

/-- The corrupt party sends `j` any bits. -/
def send (j : Party) (m : Bits) : Net α := corrupt.elim N (N.push · j m)

/-- The next message from the honest party `i`, if there is one, reaches `j`. -/
def deliver (i j : Party) : Net α := (N.sent i j)[(N.arrived i j).length]?.elim N (N.push i j)

def view : View α where
  messages i j := if corrupt = some j then N.sent i j else (N.sent i j).map fun m => List.replicate m.length false
  status i := (N.trace i).status

end Net

/-! ## The set-up of `fig:rep3`, and the comparison of identifiers -/

abbrev Seed := BitVec 256
abbrev Stream := Nat → Bool

/-- What party `i` does after the set-up, given the extended identifier, its input, and the streams `σ_i` and `σ_{i+1}`. -/
abbrev Protocol := (i : Party) → (ident input : Bits) → (own nxt : Stream) → Proc Result

/-- `fresh` are the party's strings for its predecessor and its successor, and `expand j` turns the seed of `σ_j` into that stream. -/
def Protocol.start (π : Protocol) (expand : Party → Seed → Stream) (fresh : Seed × Seed) (i : Party) (ident input : Bits) :
    Proc Result :=
  .round (some (toBits fresh.1)) (some (toBits fresh.2)) true true fun a b =>
  if a.length ≠ 256 ∨ b.length ≠ 256 then .stop else
  .round (some ident) (some ident) true true fun a' b' =>
  if a' ≠ ident ∨ b' ≠ ident then .stop else
  π i ident input (expand i (fresh.1 ^^^ ofBits 256 a)) (expand (i + 1) (fresh.2 ^^^ ofBits 256 b))

/-- The protocol uses only the first `B` bits of a stream. -/
def Protocol.Reads (π : Protocol) (B : Nat) : Prop := ∀ i ident input (own nxt own' nxt' : Stream),
  (∀ n, n < B → own n = own' n ∧ nxt n = nxt' n) → π i ident input own nxt = π i ident input own' nxt'

end Faest.Rep3
