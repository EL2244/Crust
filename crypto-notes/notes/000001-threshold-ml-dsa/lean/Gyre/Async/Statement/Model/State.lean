import Gyre.Async.Statement.Model.Log
import Gyre.Async.Statement.Model.Values
/-! # Processes, the network and what a process reads

This module defines processes, the state of the game, the result of a step, and the reads of a process's memory.

A process is one start from a disk, with fresh random bytes and a memory of its own. No rule writes to a disk, so a
disk is no part of the state. The table of processes only grows, and a process's number in it stands for its life
(rule J1). A party may have any number of running processes. The new life of rule L6 enters as a new process of the
party. No session of the old process lists the new life, and the old process serves on. A stopped process takes no
step again. The model keeps its memory as a record that only the claims read.

A process acts in a session only while the session is open on its log. A log only grows, so an erased session stays
erased (rules R5, R16). This holds in the game alone. Elsewhere the model drops a closed session's facts and entries
and reads the number of rule J4 instead.

The model takes signatures as ideal. The adversary signs for corrupt parties, and otherwise it can only repeat what
honest processes signed. The adversary may put any values into its own messages, even values that it could only guess. -/

namespace Gyre.Async

/-- A process: its party, its life, whether it still runs, one log for each sequencer, and its memory of facts, newest
first. -/
structure Proc (P A : Type) where
  party : P
  /-- The life of the party that this process runs. -/
  life : ℕ
  /-- The process still runs. A stopped process takes no step again. -/
  up : Bool
  /-- The log that the process keeps for each sequencer, indexed by the sequencer's number. -/
  logs : ℕ → Log P A
  /-- The facts that the process holds, newest first. -/
  mem : List (Fact P A)

/-- An item with the number and party of the process that made it. -/
structure Ev (P α : Type) where
  /-- The number of the process that made the item. -/
  pid : ℕ
  /-- The party of the process that made the item. -/
  p : P
  /-- The item. -/
  x : α

/-- The state of the game: the table of processes, the network and the list of signatures. -/
structure State (P A : Type) where
  /-- The table of processes. A process's index in the table is its number. -/
  procs : List (Proc P A)
  /-- Each message of an honest process with its receiving party, oldest first. -/
  net : List (Ev P (P × Msg P A))
  /-- What honest processes signed, newest first. -/
  sigs : List (Ev P (Signed P A))

/-- What a step of a process adds: facts, messages and signatures. -/
structure Res (P A : Type) where
  /-- The facts that the step adds to the process's memory. -/
  facts : List (Fact P A) := []
  /-- The messages that the step sends, each with its receiving party. -/
  posts : List (P × Msg P A) := []
  /-- What the process signs in the step. -/
  sigs : List (Signed P A) := []

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace State

/-- The state before the game. It has no processes, no messages and no signatures. -/
def init : State P A := ⟨[], [], []⟩

variable (s : State P A)

/-- Adds the result `r` of a step of the process `x` with number `pid`. The function puts the facts of `r` in front of the
memory of `x` and appends the messages of `r` to the network. It puts the signatures of `r` in front of the list of
signatures. Each message and signature carries `pid` and the party of `x`. -/
def add (pid : ℕ) (x : Proc P A) (r : Res P A) : State P A :=
  { s with
    procs := s.procs.set pid { x with mem := r.facts ++ x.mem }
    net := s.net ++ r.posts.map fun y => ⟨pid, x.party, y⟩
    sigs := (r.sigs.map fun y => ⟨pid, x.party, y⟩) ++ s.sigs }

/-- The process with number `pid`, if it exists and still runs. -/
def running (pid : ℕ) : Option (Proc P A) := (s.procs[pid]?).filter (·.up)

end State

namespace Proc

variable (x : Proc P A)

/-- The process holds this fact. -/
def has (y : Fact P A) : Bool := decide (y ∈ x.mem)

/-- The log that the process keeps for the session's sequencer. -/
def lg (s : Sid P A) : Log P A := x.logs s.hd.sequencer

/-- The position and share with which the process joined the session. -/
def joinedAt (s : Sid P A) : Option (ℕ × Share A) :=
  x.mem.findSome? fun y => match y with
    | .joined s' j sh => if s' = s then some (j, sh) else none
    | _ => none

/-- The kept frames of position `h` in the session, newest first. -/
def frames (s : Sid P A) (h : ℕ) : List (Pay P A) :=
  x.mem.filterMap fun y => match y with
    | .got s' h' pay => if s' = s ∧ h' = h then some pay else none
    | _ => none

/-- The newest kept frame of position `h` in the session under the name `nm`. -/
def frame (s : Sid P A) (h : ℕ) (nm : Name) : Option (Pay P A) :=
  (x.frames s h).find? fun pay => decide (pay.name = nm)

/-- The statements of position `h` on the dealings of number `b`, newest first. The function takes only statements that
reached the process in frames from `h`. -/
def stmts (s : Sid P A) (b h : ℕ) : List (Stmt P A) :=
  (x.frames s h).filterMap fun pay => match pay with
    | .stmt st => if st.b = b then some st else none
    | _ => none

/-- The own header of dealer `i` in dealing `b`, as rule D6 defines it. It is the header of `i`'s frame that the process
kept, whether or not the rest of that frame passes. -/
def firstHd (s : Sid P A) (b i : ℕ) : Option (Header P A) :=
  x.mem.findSome? fun y => match y with
    | .first s' i' H => if s' = s ∧ i' = i ∧ H.b = b then some H else none
    | _ => none

/-- The key and item under which the dealing of `i` is good on the header `H`. -/
def goodOn (s : Sid P A) (i : ℕ) (H : Header P A) : Option (List A × List A) :=
  x.mem.findSome? fun y => match y with
    | .good s' i' H' key item => if s' = s ∧ i' = i ∧ H' = H then some (key, item) else none
    | _ => none

/-- The value k_l(0) that a rebuild under the header `H` of dealer `i` let the process use (rule D14). -/
def keyedOn (s : Sid P A) (i : ℕ) (H : Header P A) : Option A :=
  x.mem.findSome? fun y => match y with
    | .keyed s' i' H' k => if s' = s ∧ i' = i ∧ H' = H then some k else none
    | _ => none

/-- The process's points of the dealing of `i` on the header `H`. -/
def ptsOn (s : Sid P A) (i : ℕ) (H : Header P A) : Option (List A) :=
  x.mem.findSome? fun y => match y with
    | .pts s' i' H' xs => if s' = s ∧ i' = i ∧ H' = H then some xs else none
    | _ => none

/-- The keys and header of the process's own dealing `b`. -/
def dealtAt (s : Sid P A) (b : ℕ) : Option (List (List A) × Header P A) :=
  x.mem.findSome? fun y => match y with
    | .dealt s' keys H => if s' = s ∧ H.b = b then some (keys, H) else none
    | _ => none

/-- The header of the process's own dealing `b`. -/
def dealtHd (s : Sid P A) (b : ℕ) : Option (Header P A) := (x.dealtAt s b).map (·.2)

/-- The keys of the process's own dealing `b`. -/
def dealtKeys (s : Sid P A) (b : ℕ) : Option (List (List A)) := (x.dealtAt s b).map (·.1)

/-- The process's last statement on the dealings of number `b` in the session. -/
def lastSaid (s : Sid P A) (b : ℕ) : Option (Stmt P A) :=
  x.mem.findSome? fun y => match y with
    | .said st => if st.sid = s ∧ st.b = b then some st else none
    | _ => none

/-- Rule D9: the process has seen the test of rule D14 fail on a dealing of party `q`, in any session. -/
def bans (q : P) : Bool :=
  x.mem.any fun y => match y with
    | .failed _ _ _ q' => decide (q' = q)
    | _ => false

/-- The entry with the decision of kind `k` in the session, if the process holds one. -/
def heldDec (s : Sid P A) (k : Dec) : Option (Entry P A) :=
  x.mem.findSome? fun y => match y with
    | .held e => if e.dec = some (s, k) then some e else none
    | _ => none

/-- The values of a step that the process decoded or took. -/
def openedAt (s : Sid P A) (st : Step) : Option (List A) :=
  x.mem.findSome? fun y => match y with
    | .opened s' st' xs => if s' = s ∧ st' = st then some xs else none
    | _ => none

/-- The taken values of each step in `sts`, each paired with its step, if the process has them all. -/
def openedAll (s : Sid P A) (sts : List Step) : Option (List (Step × List A)) :=
  sts.mapM fun st => (x.openedAt s st).map fun xs => (st, xs)

/-- The process has made its points of the step in the run. -/
def usedStep (s : Sid P A) (st : Step) (run : ℕ) : Bool :=
  x.mem.any fun y => match y with
    | .used s' st' run' _ => decide (s' = s ∧ st' = st ∧ run' = run)
    | _ => false

/-- The digest of the step that the process holds (rule K4). -/
def heldDigest (s : Sid P A) (st : Step) : Option (Digest P A) :=
  x.mem.findSome? fun y => match y with
    | .digestHeld dg => if dg.sid = s ∧ dg.st = st then some dg else none
    | _ => none

/-- The proof of prover `j` in the step and run that the process holds. -/
def heldProof (s : Sid P A) (st : Step) (run j : ℕ) : Option (Proof P A) :=
  x.mem.findSome? fun y => match y with
    | .proofHeld s' st' run' j' pf => if s' = s ∧ st' = st ∧ run' = run ∧ j' = j then some pf else none
    | _ => none

/-- The values of F′, G′ and S′ at `j` that the process decoded for prover `j` in the step and run. -/
def endsAt (s : Sid P A) (st : Step) (run j : ℕ) : Option (List A) :=
  x.mem.findSome? fun y => match y with
    | .ends s' st' run' j' xs => if s' = s ∧ st' = st ∧ run' = run ∧ j' = j then some xs else none
    | _ => none

/-- The share that the process kept from the give of party `q` in the session. -/
def givenBy (q : P) (s : Sid P A) : Option (Share A) :=
  x.mem.findSome? fun y => match y with
    | .given q' s' v => if q' = q ∧ s' = s then some v else none
    | _ => none

/-- The share and openings that the process decoded under the session id `s`. -/
def decodedAt (s : Sid P A) : Option (Share A) :=
  x.mem.findSome? fun y => match y with
    | .decoded s' v => if s' = s then some v else none
    | _ => none

/-- Rule R15: the process approves the session's task with its kind, tag, output's hash and committees. The approval holds
only while each of these committees is approved. A signing session has one committee, so the test skips the target
committee for the kind `sign`. The specification tests each act in a line against this approval, as the application
last told it. The model tests the approval only at a join and at a give, and it never withdraws an approval. So the
model allows more runs than the specification. -/
def approvesTask (s : Sid P A) : Bool :=
  x.has (.ok (.committee s.committee)) && (decide (s.hd.kind = .sign) || x.has (.ok (.committee s.hd.target))) &&
    x.has (.ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target))

end Proc

/-- Rule R4: a message to each member of the session. The sender at position `j` takes its own message from memory as a
`got` fact. For each other member `l`, the function records a `made` fact. -/
def toAll (s : Sid P A) (j : ℕ) (pay : ℕ → Pay P A) : List (Fact P A) :=
  s.members.map fun l => if l = j then .got s j (pay j) else .made s l (pay l)

/-- The message `m` to the parties at the positions `js` of the session's committee. The function skips positions without
a party. -/
def toParties (s : Sid P A) (js : List ℕ) (m : Msg P A) : List (P × Msg P A) :=
  js.filterMap fun l => (s.party l).map fun q => (q, m)

/-- The frame from position `j` to position `l` under their listed lives, with its receiving party. A missing life reads
as 0. The result is `none` if position `l` has no party. -/
def framed (s : Sid P A) (j l : ℕ) (pay : Pay P A) : Option (P × Msg P A) :=
  (s.party l).map fun q => (q, .frame ⟨s, j, (s.life j).getD 0, l, (s.life l).getD 0, pay⟩)

namespace Ctx

variable (c : Ctx K A P)

/-- Party `q`'s signature on `b` passes: either `q` is corrupt, or an honest process of `q` signed `b`. -/
def auth (s : State P A) (q : P) (b : Signed P A) : Bool :=
  c.cor q || s.sigs.any fun y => decide (y.p = q ∧ y.x = b)

/-- The session is open on the process's log for the session's sequencer. The test reads no parameter. -/
def current (_c : Ctx K A P) (x : Proc P A) (s : Sid P A) : Bool := (x.lg s).isOpen s

/-- The position and share of a member that has not erased the session. Rule R5: a process acts in no session that it
erased. -/
def live (x : Proc P A) (s : Sid P A) : Option (ℕ × Share A) := if c.current x s then x.joinedAt s else none

/-- The process's own point for the value `v` of the dealing of `i` under the header `H`, as a source. The function reads
the point at the index of `v` in the layout for the previous header of `H`. A missing point reads as 0. -/
def myPt (x : Proc P A) (s : Sid P A) (i : ℕ) (H : Header P A) (v : Val) : A :=
  ((x.ptsOn s i H).getD []).getD ((c.layout s H.prev).idxOf v) 0

end Ctx

end Gyre.Async
