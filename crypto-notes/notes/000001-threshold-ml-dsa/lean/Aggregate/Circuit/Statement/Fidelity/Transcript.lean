import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # The inner transcript inside the outer circuit

This module defines the rows that the outer circuit records when it runs the transcript of the inner hash, as given in
section 2 of specs/aggregate-proof-system.md. Each call of the permutation p12 becomes one instance of a call bank.
Its input lanes hold free proof words or are tied to absorbed words, to zero, to the capacity lanes of an earlier
call, or to an initial state with the salt words, as section 5 of specs/aggregate-proof-system.md describes. An
element of E_4 takes four words and a digest seven. The module also defines a salted hash with a tag, which runs a
given step after each call. -/

namespace Aggregate.Iop.Fidelity.Transcript

/-- The state of a transcript in the circuit: `cap` holds the capacity lanes 17 to 24 for the next Flush, `msg` and `icap`
hold the absorbed words and the input capacity lanes of the last Flush, and `src` is the number of the call whose
output is the buffer. `slots` holds the pending lanes of the open call `id`, each a form for a fixed word or `none`
for a free word, and a call is open exactly when `slots` is not empty. `sq` counts the words read from the buffer, `j`
is the counter and `called` says whether a call was made, while `drawn` (a draw came since the last Flush) and `log`
(the absorbed words by round) fix no row. -/
structure Tr (R : Type) where
  (cap msg icap : List (Lc R))
  src : Nat := 0
  id : Nat := 0
  slots : List (Option (Lc R)) := []
  sq : Nat := 7
  j : Nat := 0
  called : Bool := false
  drawn : Bool := false
  log : List (List (List (Lc R))) := []

/-- A program that records rows of the circuit and carries one transcript state `Tr`. -/
abbrev T (R : Type) := StateT (Tr R) (M R)

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Marks the build as failed if `b` holds. It records no row. -/
def panic (b : Bool) : M R Unit := modify fun s => { s with bad := s.bad || b }

/-- Runs a step that records rows and leaves the transcript state unchanged. -/
def lift {α : Type} (p : M R α) : T R α := fun t => do
  let a ← p
  pure (a, t)

/-- Returns the next free number for a call of the permutation and advances the count of calls. -/
def alloc : M R Nat := fun s => (s.units, { s with units := s.units + 1 })

/-- Records call `id` of the permutation on the lanes `m` and the capacity lanes `cap`. It first writes two rows that tie
the input columns 16 to 23, which are lanes 17 to 24, to `cap`. It then writes up to four rows for input lanes 0 to 15, four
lanes a row, where `tie` gives the constraint of each lane from `m` and a lane `none` stays free, so a group of four free lanes makes no row. -/
def run (id : Nat) (m : List (Option (Lc R))) (cap : List (Lc R)) : M R Unit := do
  modify fun s => { s with ran := id :: s.ran }
  let _ ← seq (fun g => linRow O ((List.range 4).map fun p =>
    some (add O (var O (unitCol id (16 + (4 * g + p)))) (cap.getD (4 * g + p) [])))) (List.range 2)
  let _ ← seq (fun g => linRow O ((List.range 4).map fun p => tie O id m (4 * g + p))) (List.range 4)
  pure ()

/-- Gives `n` columns of call `id`, from column `a` on, as forms. Columns 49 to 55 are output lanes 0 to 6, and columns 56
to 63 are output lanes 17 to 24. -/
def cols (id a n : Nat) : List (Lc R) := (List.range n).map fun l => var O (unitCol id (a + l))

/-- The domain 0x2c of transcripts, at its place in lane 23 of the initial state. -/
def modeFs : Nat := 0x2c * 2 ^ 16

/-- The state of Init(tag) under the salt `salt`. Its capacity lanes are the salt words 0 to 5 in lanes 17 to 22, `tag`
plus `modeFs` in lane 23 and salt word 6 in lane 24. No word is pending and no call is made. -/
def new (salt : Nat → Lc R) (tag : Lc R) : Tr R :=
  let cap := (List.range 6).map salt ++ [add O tag (const O modeFs), salt 6]
  { cap, msg := [], icap := cap }

/-- Init(tag) under the salt `salt`, with the tag given as a constant. It marks the build as failed if `tag` is 2^16 or
more. In every case it returns the fresh transcript that `new` builds with the constant `tag`. -/
def newConst (salt : Nat → Lc R) (tag : Nat) : M R (Tr R) := do
  panic (decide (2 ^ 16 ≤ tag))
  pure (new O salt (const O tag))

/-- Returns the number of the open call, or a fresh number if no call is open. -/
def unit (t : Tr R) : M R Nat := if t.slots.isEmpty then alloc else pure t.id

/-- The Flush of the transcript: it records the open call, or a new call if no word is pending, on the pending lanes and
the current capacity. It keeps this input in `msg` and `icap`, takes output lanes 17 to 24 as the next capacity and
the output as the buffer, and resets `sq` and `j` to zero. It adds the absorbed words to `log`, in a new round if a
draw came since the last Flush. -/
def call : T R Unit := fun t => do
  let id ← unit t
  run O id t.slots t.cap
  let m := absorbed O id t.slots
  pure ((), { t with
    cap := cols O id 56 8, msg := m, icap := t.cap, src := id, slots := [], sq := 0
    j := 0, called := true, drawn := false
    log := if t.drawn then [m] :: t.log else (m :: t.log.headD []) :: t.log.tail })

/-- Makes a `call` if the number of pending words passes the test `b`, and does nothing otherwise. -/
def callIf (b : Nat → Bool) : T R Unit := fun t =>
  if b t.slots.length then call O t else pure ((), t)

/-- Appends one lane to the open call, after a `call` if 16 words are pending. A fixed lane `some w` gives `w`, and a free
lane `none` gives the variable of that input column. -/
def put (x : Option (Lc R)) : T R (Lc R) := do
  callIf O (· == 16)
  fun t => do
    let id ← unit t
    pure (x.getD (var O (unitCol id t.slots.length)), { t with id, slots := t.slots ++ [x] })

/-- Absorbs the fixed word `w` into the transcript. The build fails unless `w` is a form that `kv` accepts. -/
def absorb (w : Lc R) : T R Unit := do
  lift (panic (!kv O w))
  let _ ← put O (some w)
  pure ()

/-- The ReadK of the transcript. It absorbs one proof word as a free input lane and returns it. -/
def readK : T R (Lc R) := put O none

/-- The Boundary of the transcript. It makes a `call` if any word is pending. -/
def boundary : T R Unit := callIf O (· != 0)

/-- Makes a `call` if the pending words and `k` more words would exceed 16. -/
def room (k : Nat) : T R Unit := callIf O fun n => decide (16 < n + k)

/-- Runs `f` on each index of the list in order and returns the results in that order. -/
def seqT {ι α : Type} (f : ι → T R α) : List ι → T R (List α)
  | [] => pure []
  | i :: l => do
    let a ← f i
    let r ← seqT f l
    pure (a :: r)

/-- Runs `f` on each element of `l` in order and returns the results. It calls `flush` on the row builder before each step
and once more after the last step. -/
def eachT {ι α : Type} (l : List ι) (f : ι → T R α) : T R (List α) := do
  let r ← seqT (fun i => do lift (flush O); f i) l
  lift (flush O)
  pure r

/-- Reads `n` proof words in turn with `readK`. -/
def readKs (n : Nat) : T R (List (Lc R)) := seqT (fun _ => readK O) (List.range n)

/-- Reads `n` runs of 16 proof words each as free lanes, absorbing them into the transcript. It returns all 16 n words in
reading order. -/
def readCalls (n : Nat) : T R (List (Lc R)) := do
  let w ← eachT O (List.range n) fun _ => readKs O 16
  pure w.flatten

/-- Joins four words, the limbs from the lowest up, into one element of E_4. -/
def joined (w : List (Lc R)) : Lc R := joinAt O O.y (w.map some) 0 []

/-- The ReadE of the transcript. It makes a `call` if fewer than four lanes are left. It then absorbs four proof words and
returns them as one element of E_4. -/
def readE : T R (Lc R) := do
  room O 4
  let w ← readKs O 4
  pure (joined O w)

/-- Performs ReadE `n` times and returns the `n` elements of E_4 in reading order. -/
def readEs (n : Nat) : T R (List (Lc R)) := seqT (fun _ => readE O) (List.range n)

/-- Reads `n` proof words as free lanes and then makes a call of the permutation that absorbs them. It returns the `n`
words. -/
def block (n : Nat) : T R (List (Lc R)) := do
  let x ← readKs O n
  call O
  pure x

/-- ReadList(n): after a Boundary, it reads 4 n proof words limb-major, absorbing each limb in runs of 16 with a call
after each run. It returns the `n` elements of E_4, where element `i` joins word `i` of each of the four limbs. -/
def readList (n : Nat) : T R (List (Lc R)) := do
  boundary O
  let w ← eachT O (List.range 4) fun _ =>
    eachT O (List.range ((n + 15) / 16)) fun b => block O (min 16 (n - b * 16))
  pure ((List.range n).map fun i => joined O (w.map fun l => (l.getD (i / 16) []).getD (i % 16) []))

/-- ReadDigests(n): after a Boundary, it reads 7 n proof words, absorbing two digests at a time with a call after each
pair. It returns the words of all digests in one list, seven words a digest. -/
def readDigests (n : Nat) : T R (List (Lc R)) := do
  boundary O
  let w ← eachT O (List.range ((n + 1) / 2)) fun b => block O (7 * min 2 (n - b * 2))
  pure w.flatten

/-- Refills the buffer when a draw runs past its seven words, and the build fails unless `j` is below 31. It records a new
call on the input `msg` and `icap` of the last Flush, with j + 1 added into lane 22. It takes the output of this call
as the buffer, sets `sq` to 0 and raises `j` by one. -/
def counter : T R Unit := fun t => do
  panic (decide (31 ≤ t.j))
  let id ← alloc
  run O id (t.msg.map some) (t.icap.set 5 (add O (t.icap.getD 5 []) (const O (t.j + 1))))
  pure ((), { t with src := id, sq := 0, j := t.j + 1 })

/-- The first step of Squeeze(n). It makes a `call` if a word is pending or no call was made. Otherwise it runs `counter`
if `sq` plus `n` exceeds 7, and does nothing if not. -/
def refill (n : Nat) : T R Unit := fun t =>
  if !t.slots.isEmpty || !t.called then call O t
  else if 7 < t.sq + n then counter O t else pure ((), t)

/-- The Squeeze(n) of the transcript, where the build fails unless `n` lies from 1 to 7. After `refill`, it returns the
`n` words from place `sq` on among the buffer's output lanes 0 to 6. It then advances `sq` by `n` and marks that a
draw was made. -/
def squeeze (n : Nat) : T R (List (Lc R)) := do
  lift (panic (decide (n < 1 ∨ 7 < n)))
  refill O n
  fun t => pure (((cols O t.src 49 7).drop t.sq).take n, { t with sq := t.sq + n, drawn := true })

/-- The ChalE of the transcript. It squeezes four words and joins them into one challenge in E_4. -/
def chal : T R (Lc R) := do
  let w ← squeeze O 4
  pure (joined O w)

/-- Draws `n` challenges in E_4, each by ChalE, and returns them in drawing order. -/
def chals (n : Nat) : T R (List (Lc R)) := seqT (fun _ => chal O) (List.range n)

/-- ChalW: squeezes one word from the transcript and returns it. -/
def chalK : T R (Lc R) := do
  let w ← squeeze O 1
  pure (w.getD 0 [])

/-- Grind(bits): for `bits` = 0 it does nothing. Otherwise it reads one free proof word as the nonce, draws one word `w`
by ChalW, and adds rows that require w AND (2^bits - 1) to be zero. It marks the build as failed if `bits` is 64 or
more. -/
def grind (bits : Nat) : T R Unit :=
  if bits = 0 then pure () else do
    let _ ← readK O
    let w ← chalK O
    lift (panic (decide (64 ≤ bits)))
    let m ← lift (and O w (const O (2 ^ bits - 1)))
    lift (zeroK O m)

/-- Records the last n + 1 calls of one hash, from place `k` on: each call but the last takes the next 16 lanes of `m` and
passes its output lanes 17 to 24 on as the next `cap`, and the last call takes the rest of `m`. After each call, `f`
runs on its place and its absorbed words and carries `b`, with a `flush` before each call but the last, and before and
after the last only if `loop` holds. It returns all absorbed words, the number of the last call and the final `b`. -/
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

/-- Hash(m, dom, tag) under the salt `salt`, in max(1, ceil(|m| / 16)) calls, with `f` run after each call as in
`callsWith`. The initial state has salt words 0 to 5 in lanes 17 to 22, tag + 2^16 dom + 2^40 |m| in lane 23 and salt
word 6 in lane 24, and the build is marked as failed if `dom` is 0, is 0x29, is at least 2^24, or if |m| is at least
2^24. It returns the message's words, the seven digest words (output lanes 0 to 6 of the last call) and the final
value of `b`. -/
def hashWith {β : Type} (salt : Nat → Lc R) (dom : Nat) (tag : Lc R) (m : List (Option (Lc R)))
    (f : Nat → List (Lc R) → β → M R β) (b : β) : M R (List (Lc R) × List (Lc R) × β) := do
  panic (decide (dom = 0 ∨ 2 ^ 24 ≤ dom ∨ 2 ^ 24 ≤ m.length ∨ dom = 0x29))
  let n := (m.length - 1) / 16
  let iv := add O tag (const O (dom * 2 ^ 16 + m.length * 2 ^ 40))
  let r ← callsWith O f (n != 0) n 0 m (fun l => if l < 6 then salt l else if l = 6 then iv else salt 6) b
  pure (r.1, cols O r.2.1 49 7, r.2.2)

end Aggregate.Iop.Fidelity.Transcript
