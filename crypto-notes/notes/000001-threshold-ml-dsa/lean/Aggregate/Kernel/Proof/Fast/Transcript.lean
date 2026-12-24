import Aggregate.Circuit.Statement.Fidelity.Transcript
import Aggregate.Kernel.Proof.Fast.Recorder
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Transcript

export Aggregate.Iop.Fidelity.Transcript (Tr)

export Aggregate.Iop.Fidelity.Transcript (T)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def panic (b : Bool) : M R Unit := fun s => cond b ((), dead) ((), s)

export Aggregate.Iop.Fidelity.Transcript (lift)

def alloc : M R Nat := fun s =>
  match s with
  | ⟨_, _, _, pe, _, _, nP, nG, nL, w, u, n, bad⟩ => lit (Nat.succ u) fun k => (u, st pe nP nG nL w k n bad)

def run (id : Nat) (m : List (Option (Lc R))) (cap : List (Lc R)) : M R Unit := fun s =>
  cond (Ck.unit R id) (lit (unitCol id 0) fun c =>
    unitRows O c m (cap.headD []) (cap.tail.headD []) (cap.tail.tail.headD []) (cap.tail.tail.tail.headD [])
      ((tail4 cap).headD []) ((tail4 cap).tail.headD []) ((tail4 cap).tail.tail.headD []) ((tail4 cap).tail.tail.tail.headD []) s)
    ((), dead)

def colsFrom : Nat → Nat → List (Lc R)
  | 0, _ => []
  | n + 1, c => [(c, O.ck 1)] :: lit (Nat.succ c) (colsFrom n)

def cols (id a n : Nat) : List (Lc R) := lit (unitCol id a) (colsFrom O n)

export Aggregate.Iop.Fidelity.Transcript (modeFs)

def new (salt : Nat → Lc R) (tag : Lc R) : Tr R :=
  let cap := (List.range 6).map salt ++ [add O tag (const O modeFs), salt 6]
  { cap, msg := [], icap := cap }

def newConst (salt : Nat → Lc R) (tag : Nat) : M R (Tr R) := do
  panic (decide (2 ^ 16 ≤ tag))
  pure (new O salt (const O tag))

def unit (t : Tr R) : M R Nat := if t.slots.isEmpty then alloc else pure t.id

def call : T R Unit := fun t => do
  let id ← unit t
  run O id t.slots t.cap
  let m := absorbed O id t.slots
  pure ((), { t with
    cap := cols O id 56 8, msg := m, icap := t.cap, src := id, slots := [], sq := 0
    j := 0, called := true, drawn := false
    log := if t.drawn then [m] :: t.log else (m :: t.log.headD []) :: t.log.tail })

def callIf (b : Nat → Bool) : T R Unit := fun t =>
  if b t.slots.length then call O t else pure ((), t)

def put (x : Option (Lc R)) : T R (Lc R) := do
  callIf O (· == 16)
  fun t => do
    let id ← unit t
    pure (x.getD (var O (unitCol id t.slots.length)), { t with id, slots := t.slots ++ [x] })

def absorb (w : Lc R) : T R Unit := do
  lift (panic (!kv O w))
  let _ ← put O (some w)
  pure ()

def readK : T R (Lc R) := put O none

def boundary : T R Unit := callIf O (· != 0)

def room (k : Nat) : T R Unit := callIf O fun n => decide (16 < n + k)

export Aggregate.Iop.Fidelity.Transcript (seqT)

def eachT {ι α : Type} (l : List ι) (f : ι → T R α) : T R (List α) := do
  let r ← seqT (fun i => do lift (flush O); f i) l
  lift (flush O)
  pure r

def readFree (n : Nat) (t : Tr R) (id len : Nat) : List (Lc R) × Tr R :=
  match t with
  | ⟨cap, msg, icap, src, _, slots, sq, j, called, drawn, log⟩ =>
    (lit (unitCol id len) (colsFrom O n), ⟨cap, msg, icap, src, id, slots ++ List.replicate n none, sq, j, called, drawn, log⟩)

def readKs (n : Nat) : T R (List (Lc R)) := fun t s =>
  lit t.slots.length fun len =>
    cond (Nat.ble (Nat.add len n) 16 && Nat.ble 1 n)
      (match unit t s with
        | (id, s) => (readFree O n t id len, s))
      (seqT (fun _ => readK O) (List.range n) t s)

def readCalls (n : Nat) : T R (List (Lc R)) := do
  let w ← eachT O (List.range n) fun _ => readKs O 16
  pure w.flatten

def joined (w : List (Lc R)) : Lc R := joinAt O O.y (w.map some) 0 []

def readE : T R (Lc R) := do
  room O 4
  let w ← readKs O 4
  pure (joined O w)

def readEs (n : Nat) : T R (List (Lc R)) := seqT (fun _ => readE O) (List.range n)

def block (n : Nat) : T R (List (Lc R)) := do
  let x ← readKs O n
  call O
  pure x

def readList (n : Nat) : T R (List (Lc R)) := do
  boundary O
  let w ← eachT O (List.range 4) fun _ =>
    eachT O (List.range ((n + 15) / 16)) fun b => block O (min 16 (n - b * 16))
  pure ((List.range n).map fun i => joined O (w.map fun l => (l.getD (i / 16) []).getD (i % 16) []))

def readDigests (n : Nat) : T R (List (Lc R)) := do
  boundary O
  let w ← eachT O (List.range ((n + 1) / 2)) fun b => block O (7 * min 2 (n - b * 2))
  pure w.flatten

def counter : T R Unit := fun t => do
  panic (decide (31 ≤ t.j))
  let id ← alloc
  run O id (t.msg.map some) (t.icap.set 5 (add O (t.icap.getD 5 []) (const O (t.j + 1))))
  pure ((), { t with src := id, sq := 0, j := t.j + 1 })

def refill (n : Nat) : T R Unit := fun t =>
  if !t.slots.isEmpty || !t.called then call O t
  else if 7 < t.sq + n then counter O t else pure ((), t)

def squeeze (n : Nat) : T R (List (Lc R)) := do
  lift (panic (decide (n < 1 ∨ 7 < n)))
  refill O n
  fun t => pure (((cols O t.src 49 7).drop t.sq).take n, { t with sq := t.sq + n, drawn := true })

def chal : T R (Lc R) := do
  let w ← squeeze O 4
  pure (joined O w)

def chals (n : Nat) : T R (List (Lc R)) := seqT (fun _ => chal O) (List.range n)

def chalK : T R (Lc R) := do
  let w ← squeeze O 1
  pure (w.getD 0 [])

def grind (bits : Nat) : T R Unit :=
  if bits = 0 then pure () else do
    let _ ← readK O
    let w ← chalK O
    lift (panic (decide (64 ≤ bits)))
    let m ← lift (and O w (const O (2 ^ bits - 1)))
    lift (zeroK O m)

def callsWith {β : Type} (f : Nat → List (Lc R) → β → M R β) (loop : Bool) :
    Nat → Nat → List (Option (Lc R)) → (Nat → Lc R) → β → M R (List (Lc R) × Nat × β)
  | 0, k, m, cap, b => do
    flushIf O loop
    let id ← unitA O m cap
    let b ← f k (absorbed O id m) b
    flushIf O loop
    pure (absorbed O id m, id, b)
  | n + 1, k, m, cap, b => do
    flush O
    let id ← unitA O (m.take 16) cap
    let b ← f k (absorbed O id (m.take 16)) b
    let r ← callsWith f loop n (k + 1) (m.drop 16) (fun l => var O (unitCol id (56 + l))) b
    pure (absorbed O id (m.take 16) ++ r.1, r.2)

def hashWith {β : Type} (salt : Nat → Lc R) (dom : Nat) (tag : Lc R) (m : List (Option (Lc R)))
    (f : Nat → List (Lc R) → β → M R β) (b : β) : M R (List (Lc R) × List (Lc R) × β) := do
  panic (decide (dom = 0 ∨ 2 ^ 24 ≤ dom ∨ 2 ^ 24 ≤ m.length ∨ dom = 0x29))
  let n := (m.length - 1) / 16
  let iv := add O tag (const O (dom * 2 ^ 16 + m.length * 2 ^ 40))
  let r ← callsWith O f (n != 0) n 0 m (fun l => if l < 6 then salt l else if l = 6 then iv else salt 6) b
  pure (r.1, cols O r.2.1 49 7, r.2.2)

end Aggregate.Iop.Fidelity.Fast.Transcript
