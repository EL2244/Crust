import Mathlib

/-!
# Copies of a process that share a log

This file states the combinatorial core of Theorem 1 of proofs/glaze-lasting-copies.md, a bound on copies, restores and repeated bytes (the logged form), under
rules M1 to M3, L1 to L3 and resume of its section 2. One honest party has an intact log. The adversary starts its processes on bytes of its choice,
copies them between any two accesses to the log, and moves them in any order (game L). There are four claims. The calls
under one count form one chain (`ChainClaim`). An act on digits writes its marks before it shows, and no later read or write
of marks passes on this store with a marked signer (`MarksClaim`). The short program `asks` turns each play of game L into a
play of the plain game, with one process for each count and atomic steps, that shows the same (`OrderClaim`). The plain game
reads a new cell of the table of coins in each step (`FreshClaim`).

What the model takes and leaves.
* A hash is read as its input. So the value `h` of an entry is the count, the task, the bytes `r` and the list of requests,
  and the name of a store is the count of the start that made it. The proof there gets this by its stops at collisions and from a new nonce for each count. Public strings are numbers.
* The coins are one table, which game L reads at `h'` and the place of the call in its run. This place fixes `j`, and `h'`
  fixes `v`. The plain game reads the same table. The claims hold for each table, also for one that ignores the count and
  so, on the core of the witnesses, gives the key away in both games (`Witness.count_needed`). They bear on known or repeated bytes only with the step that
  the cells are uniform, independent and unseen. This step, the root key, the tag of the log and `ε_L` are not in Lean.
* The core is any program `Code`, with the keys and oracles of the party inside it. The digest of the build has no field. It
  may be read as a part of the task, which `h₀` holds and a resume takes from the entry.
* A request is a list of parts, one for each call. A step that tests digits is two calls, its tests on tags (`free`) and
  its act. Step 11 of a set-up is two calls, its tests (`other`) and its writes (`store`). Public values fix the kind of a
  call. That a core reads digits in its acts alone, and that its free calls are tests on tags, is a premise on the core. The
  claims hold for any kinds, and they mark only what an act reports.
* The types give these premises. A call reads memory, part and coins, and no caller, clock, second source or state that
  runs share. A load gets the bytes that were written under the name in its task. An act shows nothing before its write
  passes, which is the duty on time, and a write that fails shows none of its marks.
* Each move makes one access to the log at most, or writes a file. A start and a resume also load the file. The adversary sees
  the log, the place and phase of each process, the marks of a write that passes and all that a call shows, also in a replay.
* A request that fails a test of form or has no approval is a take that is not made. A process that is halted, or that ends
  on its caller or a local event, is not moved again. So each start, take and resume that passes counts as approved. The
  model leaves out two tests that only refuse: a file loads under any name that was ever written, and the writes of step 11
  follow no read of their own.
* The plain game has the changes of game U in proofs/glaze-lasting-steps.md: it shows the marks of each act, it pauses after tests on tags and
  before the write of step 11, and the adversary names the count of a start, here new each time. Here it also names the count of a
  set-up, which is the name of its store, and with each part the value `h` that picks the cell of coins. That the plain bound
  bears these changes is not in Lean. Theorem LT1 of that file proves it, where no step reads the count that files a set-up or the value `h`. A plain process
  makes a call at its moment, also if no process of game L ever shows this
  call. The last clause of `OrderAt` bounds its parts by taken requests. This is meant for a win on a message that no honest
  party approved and for caps on taken requests, by a step that is not in this file.
* Not in this file: the win, any probability and the step from one honest party to all (`Coins.Statement` has the win and
  chances on ideal coins, and this step for views and parts). Not in Lean: the plain bound, counts of sent replies, wins on
  unanswered messages, adaptive corruption, the other fields of the log (stops, marks of a failed check, names under `g`, the
  count of attempts) and logs that are not intact.
-/

namespace Glaze.Lasting.Copies

/-- A task names a pool on the store `n` with the signers `S`, or a set-up (`none`), and holds all other fields. -/
structure Task where
  pool : Option (ℕ × Finset ℕ)
  data : ℕ
deriving DecidableEq

/-- The value of an entry, read as its input: count, task, bytes `r` and the requests so far, newest first. -/
structure Hist where
  count : ℕ
  task : Task
  bytes : ℕ
  requests : List (List ℕ)
deriving DecidableEq

/-- All calls of a run, oldest first, each with its part and the value `h'` after the take of its request. The first call is
the start, at `h₀`. -/
def callsOf (c : ℕ) (t : Task) (r : ℕ) : List (List ℕ) → List (ℕ × Hist)
  | [] => [(0, ⟨c, t, r, []⟩)]
  | x :: xs => callsOf c t r xs ++ x.map fun part => (part, ⟨c, t, r, x :: xs⟩)

/-- All calls on the requests that `h` holds. -/
def Hist.calls (h : Hist) : List (ℕ × Hist) := callsOf h.count h.task h.bytes h.requests

/-- The value `h'` comes from `h` by takes. -/
def Hist.Below (h h' : Hist) : Prop := h.count = h'.count ∧ h.task = h'.task ∧ h.bytes = h'.bytes ∧ h.requests <:+ h'.requests

/-- A call reads nothing of the log (tests on tags, the start of a set-up), reads it once, is an act on digits, or makes the
two writes of step 11. -/
inductive Kind | free | other | digits | store
deriving DecidableEq

/-- The public part of a core: the cap `R_s`, the option of resume, and the kind of the last call in a list of parts. -/
structure Shape where
  cap : ℕ
  resume : Bool
  kind : Task → List ℕ → Kind

/-- The start of a pool reads name and marks, and a pool stores nothing. The start of a set-up follows its first write, and
its later steps read the note or store. -/
def Shape.act (σ : Shape) (t : Task) (parts : List ℕ) : Kind :=
  if t.pool.isSome then if parts.length ≤ 1 ∨ σ.kind t parts = .store then .other else σ.kind t parts
  else if parts.length ≤ 1 then .free else if σ.kind t parts = .store then .store else .other

/-- The kind of the call at place `i` of a run. -/
def Shape.place (σ : Shape) (h : Hist) (i : ℕ) : Kind := σ.act h.task ((h.calls.take (i + 1)).map Prod.fst)

/-- What a call shows: the partners that failed its tests on digits, reply and trace, and whether the process goes on. -/
structure Shown where
  failed : Finset ℕ
  reply : ℕ
  goesOn : Bool
deriving DecidableEq, Inhabited

/-- The secret part of a core. A process loads its memory from the count of the core, the task and a store file. A call
reads memory, part and coins. A set-up ends with a store file. -/
structure Code (Mem File Coins : Type) where
  load : ℕ → Task → Option File → Mem
  call : Mem → ℕ → Coins → Shown × Mem
  file : Mem → File

/-! ## The plain game -/

/-- A plain process: its task, the parts that it took, what it showed, and its memory until it ends. -/
structure Run (Mem : Type) where
  task : Task
  parts : List ℕ
  shown : List Shown
  mem : Option Mem

/-- The store that stands with its name, the marks, the count of set-ups, and one process at most for each count. -/
structure Plain (Mem File : Type) where
  store : Option (ℕ × File)
  marks : Finset ℕ
  setups : ℕ
  runs : ℕ → Option (Run Mem)

/-- The adversary starts a process under a new count, delivers one part, or has the store dropped. With a part it names
a value `h`, whose count picks the process. -/
inductive Ask | start (c : ℕ) (t : Task) | step (y : ℕ × Hist) | drop

/-- All pools (`true`) or all set-ups (`false`) end. -/
def endAll {Mem : Type} (pools : Bool) (runs : ℕ → Option (Run Mem)) (c : ℕ) : Option (Run Mem) :=
  (runs c).map fun ρ => if ρ.task.pool.isSome = pools then { ρ with mem := none } else ρ

/-- One atomic act of the plain party. A pool starts on the store that stands. A set-up starts under the cap if no store
stands, and ends the older one. A step refuses if a signer is marked (tests on tags come before this), and an act on digits
marks all partners that fail. The coins lie at the number of the step. A drop ends all pools. -/
def Plain.move {Mem File Coins : Type} (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins)
    (π : Plain Mem File) : Ask → Plain Mem File
  | .drop => { π with store := none, marks := ∅, runs := endAll true π.runs }
  | .start c t =>
    if (π.runs c).isSome then π else
    match t.pool, π.store with
    | some (n, _), some (n', f) =>
      if n = n' then { π with runs := Function.update π.runs c (some ⟨t, [], [], some (κ.load c t (some f))⟩) } else π
    | none, none =>
      if π.setups < σ.cap then { π with
        setups := π.setups + 1
        runs := Function.update (endAll false π.runs) c (some ⟨t, [], [], some (κ.load π.setups t none)⟩) } else π
    | _, _ => π
  | .step (x, h) =>
    match π.runs h.count with
    | some ⟨t, parts, shown, some m⟩ =>
      let k := σ.act t (parts ++ [x])
      let o := κ.call m x (coins h parts.length)
      let ended := Function.update π.runs h.count (some ⟨t, parts, shown, none⟩)
      if k = .store then
        if π.store.isNone then { π with store := some (h.count, κ.file m), marks := ∅, runs := ended } else { π with runs := ended }
      else if k ≠ .free ∧ ¬ Disjoint (t.pool.elim ∅ Prod.snd) π.marks then { π with runs := ended }
      else { π with
        marks := if k = .digits then π.marks ∪ o.1.failed else π.marks
        runs := Function.update π.runs h.count
          (some ⟨t, parts ++ [x], shown ++ [o.1], if o.1.goesOn then some o.2 else none⟩) }
    | _ => π

/-- All that the process of count `c` has shown. The adversary of the plain game sees this. -/
def Plain.shown {Mem File : Type} (π : Plain Mem File) (c : ℕ) : List Shown := (π.runs c).elim [] Run.shown

/-- The cell of coins that an act may read: the value `h` that comes with the part, and the number of the step. -/
def Plain.cell {Mem File : Type} (π : Plain Mem File) : Ask → Option (Hist × ℕ)
  | .step (_, h) => (π.runs h.count).bind fun ρ => ρ.mem.map fun _ => (h, ρ.parts.length)
  | _ => none

/-! ## Game L -/

/-- The log: count of starts, count of set-ups, note, name, marks, version and the open entries. -/
structure Log where
  count : ℕ
  setups : ℕ
  note : Option ℕ
  name : Option ℕ
  marks : Finset ℕ
  version : ℕ
  entries : List Hist
deriving DecidableEq

/-- A process stands before a call or a take (`again` after a write of M1 that failed), holds what its act has read, has
written the store file, has passed the read or the write of its call, or has ended. -/
inductive Phase | ready (again : Bool) | read (name : Option ℕ) (marks : Finset ℕ) (version : ℕ) | filed | cleared | ended
deriving DecidableEq

/-- A process: the value `h` in its memory, the number of calls that it has ended, its phase and its memory. -/
structure Proc (Mem : Type) where
  h : Hist
  place : ℕ
  phase : Phase
  mem : Mem

/-- The log, each store file that the party ever wrote, and all processes. -/
structure State (Mem File : Type) where
  log : Log
  files : ℕ → Option File
  procs : List (Proc Mem)

/-- The moves of the adversary and of the caller. Processes are named by their number. -/
inductive Move
  | start (t : Task) (r : ℕ) | take (p : ℕ) (x : List ℕ) | step (p : ℕ) | copy (p : ℕ) | resume (h : Hist) | close (c : ℕ) | drop

/-- A move may end in a read or a write of marks that passes (with the partners that it marks), or in what a call shows. -/
inductive Event | quiet | passed (h : Hist) (place : ℕ) (failed : Finset ℕ) | showed (h : Hist) (place : ℕ) (out : Shown)
deriving DecidableEq

/-- Tests that the controls leave out: the entry at a take, marks and version in the write of M1, the name, the note in the
last write of M3, the clearing of the note, and the list at a resume. The claims leave out none. -/
inductive Test | take | version | name | last | clear | list
deriving DecidableEq

/-- What a process computes by itself: its first memory, its store file, and the result of its next call. -/
structure Local (Mem File : Type) where
  load : ℕ → Task → Option File → Mem
  file : Mem → File
  answer : Proc Mem → Shown × Mem

/-- L3: a call reads the memory, its part and the coins at `h'` and its place. -/
def Code.local {Mem File Coins : Type} (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) : Local Mem File :=
  ⟨κ.load, κ.file, fun p => (p.h.calls[p.place]?).elim (default, p.mem) fun y => κ.call p.mem y.1 (coins y.2 p.place)⟩

/-- A pool reads name and marks, and a set-up reads the note. -/
def Log.admits (off : Test → Bool) (l : Log) (h : Hist) : Bool :=
  match h.task.pool with
  | some (n, S) => (off .name || l.name = some n) && Disjoint S l.marks
  | none => l.note = some h.count

/-- The test in the next access of a process to the log: a read (M1, M3), the write of M1, or the last write of M3. -/
def Log.passes (off : Test → Bool) (l : Log) (h : Hist) : Phase → Bool
  | .ready again => l.admits off h && (!again || h ∈ l.entries)
  | .read name marks version =>
    (off .name || l.name = name) && (off .version || l.marks = marks && l.version = version) && h ∈ l.entries
  | .filed => (off .last || l.note = some h.count) && l.name = none
  | _ => false

/-- The first write of a start passes: a pool needs a file under the name in its task, and a set-up the tests of M3. -/
def State.starts {Mem File : Type} (σ : Shape) (s : State Mem File) (t : Task) : Bool :=
  t.pool.elim (s.log.setups < σ.cap && s.log.name = none) fun y => (s.files y.1).isSome

/-- L2: all calls on the request before have ended. -/
def Proc.idle {Mem : Type} (p : Proc Mem) : Bool := p.phase = .ready false && p.place = p.h.calls.length

section
variable {Mem File : Type} (σ : Shape) (off : Test → Bool) (κ : Local Mem File)

/-- The next access or call of process number `i`. -/
def advance (s : State Mem File) (i : ℕ) (p : Proc Mem) : State Mem File × Event :=
  let l := s.log
  let ok := l.passes off p.h p.phase
  let put (q : Proc Mem) : State Mem File := { s with procs := s.procs.set i q }
  let o := κ.answer p
  let finish := (put ⟨p.h, p.place + 1, if o.1.goesOn then .ready false else .ended, o.2⟩, Event.showed p.h p.place o.1)
  match p.phase with
  | .ended => (s, .quiet)
  | .cleared => finish
  | .ready _ =>
    if p.h.calls.length ≤ p.place then (s, .quiet) else
    match σ.place p.h p.place with
    | .free => finish
    | .other => if ok then (put { p with phase := .cleared }, .passed p.h p.place ∅) else (put { p with phase := .ended }, .quiet)
    | .digits => (put { p with phase := if ok then .read l.name l.marks l.version else .ended }, .quiet)
    | .store =>
      ({ put { p with phase := .filed } with files := Function.update s.files p.h.count (some (κ.file p.mem)) }, .quiet)
  | .read _ marks version =>
    if ok then ({ put { p with phase := .cleared } with log := { l with marks := marks ∪ o.1.failed, version := version + 1 } },
      .passed p.h p.place o.1.failed)
    else (put { p with phase := .ready true }, .quiet)
  | .filed =>
    ({ put { p with phase := .ended } with
      log := if ok then { l with name := some p.h.count, note := if off .clear then l.note else none } else l }, .quiet)

/-- One move of game L. -/
def move (s : State Mem File) : Move → State Mem File × Event
  | .start t r =>  -- L1, and the first write of M3
    let l := s.log
    let h : Hist := ⟨l.count + 1, t, r, []⟩
    if s.starts σ t then
      match t.pool with
      | some (n, _) => (⟨{ l with count := h.count, entries := h :: l.entries }, s.files,
          s.procs ++ [⟨h, 0, .ready false, κ.load h.count t (s.files n)⟩]⟩, .quiet)
      | none => (⟨{ l with count := h.count, entries := h :: l.entries, setups := l.setups + 1, note := some h.count }, s.files,
          s.procs ++ [⟨h, 0, .ready false, κ.load l.setups t none⟩]⟩, .quiet)
    else (s, .quiet)
  | .take i x =>  -- L2
    match s.procs[i]? with
    | some p =>
      let h : Hist := { p.h with requests := x :: p.h.requests }
      if p.idle then
        if off .take || p.h ∈ s.log.entries then
          (⟨{ s.log with entries := h :: s.log.entries.filter (·.count ≠ h.count) }, s.files, s.procs.set i { p with h := h }⟩, .quiet)
        else ({ s with procs := s.procs.set i { p with phase := .ended } }, .quiet)
      else (s, .quiet)
    | none => (s, .quiet)
  | .step i => (s.procs[i]?).elim (s, .quiet) (advance σ off κ s i)
  | .copy i => ({ s with procs := s.procs ++ (s.procs[i]?).toList }, .quiet)
  | .resume h =>
    match h.task.pool with
    | some (n, _) =>
      if σ.resume && (off .list || h ∈ s.log.entries) && s.log.admits off h then
        ({ s with procs := s.procs ++ [⟨h, 0, .ready false, κ.load h.count h.task (s.files n)⟩] }, .quiet)
      else (s, .quiet)
    | none => (s, .quiet)
  | .close c => ({ s with log := { s.log with entries := s.log.entries.filter (·.count ≠ c) } }, .quiet)
  | .drop =>  -- M2
    ({ s with log := { s.log with name := none, marks := ∅, version := s.log.version + 1, entries := [] } }, .quiet)

end

/-- All of a state but memories and the contents of files. -/
def State.outside {Mem File : Type} (s : State Mem File) : State Unit Unit :=
  ⟨s.log, fun n => (s.files n).map fun _ => (), s.procs.map fun p => ⟨p.h, p.place, p.phase, ()⟩⟩

/-- What the adversary sees after a move. -/
abbrev View : Type := State Unit Unit × Event

/-- The state after `t` moves of the adversary `A`, and its views, newest first. -/
def play {S : Type} (f : S → Move → S × View) (A : List View → Move) (s₀ : S) : ℕ → S × List View
  | 0 => (s₀, [])
  | t + 1 => let r := play f A s₀ t; let y := f r.1 (A r.2); (y.1, y.2 :: r.2)

/-- An empty log, with no store or with a dealt store under the name 0. -/
def State.first {Mem File : Type} (dealt : Option File) : State Mem File :=
  ⟨⟨0, 0, none, dealt.map fun _ => 0, ∅, 0, []⟩, fun n => if n = 0 then dealt else none, []⟩

/-! ## The reduction -/

/-- The calls from place `i` on, as long as they read nothing of the log. -/
def frees (σ : Shape) (h : Hist) : List (ℕ × Hist) → ℕ → List Ask
  | [], _ => []
  | y :: ys, i => if σ.place h i = .free then .step y :: frees σ h ys (i + 1) else []

/-- The *moment* of a call is the first read of another step, write of marks or last write at its place that passes. The plain
process of this count has then made just the calls before this place. -/
def moment (σ : Shape) (off : Test → Bool) (l : Log) (shown : ℕ → List Shown) (p : Proc Unit) : Bool :=
  p.place = (shown p.h.count).length ∧ l.passes off p.h p.phase ∧
    (p.phase = .ready false → σ.place p.h p.place = .other) ∧ p.phase ≠ .ready true

/-- What the reduction asks of the plain game before a move of game L. It reads the outside of the state and what the plain
processes have shown. It delivers a part at its moment, after the start of the process if this is the first call of a pool. It
delivers a call that reads nothing of the log as soon as its request is taken and the call before it is delivered. -/
def asks (σ : Shape) (off : Test → Bool) (s : State Unit Unit) (shown : ℕ → List Shown) : Move → List Ask
  | .start t r =>
    let h : Hist := ⟨s.log.count + 1, t, r, []⟩
    if s.starts σ t && t.pool.isNone then [.start h.count t, .step (0, h)] else []
  | .take i x =>
    (s.procs[i]?).elim [] fun p =>
      let h : Hist := { p.h with requests := x :: p.h.requests }
      if p.idle && (off .take || p.h ∈ s.log.entries) then frees σ h (h.calls.drop p.place) p.place else []
  | .step i =>
    (s.procs[i]?).elim [] fun p =>
      match p.h.calls.drop p.place with
      | y :: ys =>
        if moment σ off s.log shown p then
          (if p.place = 0 then [.start p.h.count p.h.task] else []) ++ .step y :: frees σ p.h ys (p.place + 1)
        else []
      | [] => []
  | .drop => [.drop]
  | _ => []

/-- The processes of the reduction hold no memory. They repeat what the plain process of their count showed at their place. -/
def repeats (shown : ℕ → List Shown) : Local Unit Unit :=
  ⟨fun _ _ _ => (), fun _ => (), fun p => ((shown p.h.count).getD p.place default, ())⟩

/-! ## The claims -/

/-- A core with its coins, a dealt store or none, and an adversary. -/
structure Setting (Mem File Coins : Type) where
  σ : Shape
  κ : Code Mem File Coins
  coins : Hist → ℕ → Coins
  dealt : Option File
  A : List View → Move

section
variable {Mem File Coins : Type} (G : Setting Mem File Coins) (off : Test → Bool)

/-- Game L after `t` moves. -/
def Setting.logged (t : ℕ) : State Mem File × List View :=
  play (fun s m => let y := move G.σ off (G.κ.local G.coins) s m; (y.1, y.1.outside, y.2)) G.A (.first G.dealt) t

/-- The state of game L after `t` moves. -/
def Setting.state (t : ℕ) : State Mem File := (G.logged off t).1

/-- The event of move number `t`, from 0. -/
def Setting.event (t : ℕ) : Event := (G.logged off (t + 1)).2.head?.elim .quiet Prod.snd

/-- The plain game under the reduction, after `t` moves of the adversary of game L. -/
def Setting.reduced (t : ℕ) : (State Unit Unit × Plain Mem File) × List View :=
  play (fun w m =>
    let π := (asks G.σ off w.1 w.2.shown m).foldl (Plain.move G.σ G.κ G.coins) w.2
    let y := move G.σ off (repeats π.shown) w.1 m
    ((y.1, π), y)) G.A (.first (G.dealt.map fun _ => ()), ⟨G.dealt.map fun f => (0, f), ∅, 0, fun _ => none⟩) t

end

/-- **One chain.** An entry passes through values that extend one another, each once. Each process holds a value that has stood
in the log. Two processes of one count at one place hold one memory, and two calls there show the same. -/
def ChainAt (off : Test → Bool) : Prop :=
  ∀ (Mem File Coins : Type) (G : Setting Mem File Coins),
    (∀ t₁ t₂, t₁ ≤ t₂ → ∀ h₁ ∈ (G.state off t₁).log.entries, ∀ h₂ ∈ (G.state off t₂).log.entries,
      h₁.count = h₂.count → h₁.Below h₂ ∧ (h₁ = h₂ → ∀ t, t₁ ≤ t → t ≤ t₂ → h₁ ∈ (G.state off t).log.entries)) ∧
    (∀ t, ∀ p ∈ (G.state off t).procs, ∃ t₀ ≤ t, p.h ∈ (G.state off t₀).log.entries) ∧
    (∀ t₁ t₂, ∀ p₁ ∈ (G.state off t₁).procs, ∀ p₂ ∈ (G.state off t₂).procs,
      p₁.h.count = p₂.h.count → p₁.place = p₂.place → p₁.mem = p₂.mem) ∧
    ∀ t₁ t₂ h₁ h₂ i o₁ o₂, G.event off t₁ = .showed h₁ i o₁ → G.event off t₂ = .showed h₂ i o₂ → h₁.count = h₂.count →
      h₁.calls[i]? = h₂.calls[i]? ∧ o₁ = o₂

/-- **Each failure marks.** An act on digits shows its result only after a write of its marks has passed. After this write no
read of another step and no write of marks passes for a pool on the same store with a marked signer. A name does not come back,
and the marks under it only grow. The last clause covers the read of an act and the test of a resume. Such a pool may still start, and it
ends at its first read. It may take a request and show its tests on tags, and a step whose read had passed may still show its reply. -/
def MarksAt (off : Test → Bool) : Prop :=
  ∀ (Mem File Coins : Type) (G : Setting Mem File Coins),
    (∀ t h i o, G.event off t = .showed h i o → G.σ.place h i = .digits → ∃ t₀ < t, G.event off t₀ = .passed h i o.failed) ∧
    (∀ t₁ t₂ h₁ h₂ i₁ i₂ F₁ F₂ n S₁ S₂, t₁ < t₂ → G.event off t₁ = .passed h₁ i₁ F₁ → G.event off t₂ = .passed h₂ i₂ F₂ →
      h₁.task.pool = some (n, S₁) → h₂.task.pool = some (n, S₂) → Disjoint S₂ F₁) ∧
    (∀ t₁ t t₂ n, t₁ ≤ t → t ≤ t₂ → (G.state off t₁).log.name = some n → (G.state off t₂).log.name = some n →
      (G.state off t).log.name = some n ∧ (G.state off t₁).log.marks ⊆ (G.state off t).log.marks) ∧
    ∀ t₁ t₂ h₁ h₂ i F n S₁ S₂, t₁ < t₂ → G.event off t₁ = .passed h₁ i F → h₁.task.pool = some (n, S₁) →
      h₂.task.pool = some (n, S₂) → (G.state off t₂).log.admits off h₂ → Disjoint S₂ F

/-- **One order.** The adversary sees the same in game L and in the plain game under the reduction. After each move both games
hold the same name, file, marks and count of set-ups. Each plain process has the count and the task of an entry that has stood
in the log, and it took parts of the requests of this entry, in their order. -/
def OrderAt (off : Test → Bool) : Prop :=
  ∀ (Mem File Coins : Type) (G : Setting Mem File Coins) (t : ℕ),
    let s := G.state off t
    let π := (G.reduced off t).1.2
    (G.logged off t).2 = (G.reduced off t).2 ∧
    π.store.map Prod.fst = s.log.name ∧ (∀ n f, π.store = some (n, f) → s.files n = some f) ∧
    π.marks = s.log.marks ∧ π.setups = s.log.setups ∧
    ∀ c ρ, π.runs c = some ρ → ∃ t₀ ≤ t, ∃ h ∈ (G.state off t₀).log.entries,
      h.count = c ∧ h.task = ρ.task ∧ ρ.parts <+: h.calls.map Prod.fst

/-- **Fresh coins.** An act of the plain game reads the table of coins at its cell alone, and no two acts of a play have cells
with one count and one number, whatever the adversary asks. -/
def FreshClaim : Prop :=
  ∀ (Mem File Coins : Type) (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (π : Plain Mem File),
    (∀ coins' a, (∀ h i, π.cell a = some (h, i) → coins h i = coins' h i) → π.move σ κ coins a = π.move σ κ coins' a) ∧
    ∀ a as b h h' i, π.cell a = some (h, i) → ((a :: as).foldl (Plain.move σ κ coins) π).cell b = some (h', i) → h.count ≠ h'.count

/-- One chain, under all rules. -/
def ChainClaim : Prop := ChainAt fun _ => false

/-- Each failure marks, under all rules. -/
def MarksClaim : Prop := MarksAt fun _ => false

/-- One order, under all rules. -/
def OrderClaim : Prop := OrderAt fun _ => false

end Glaze.Lasting.Copies
