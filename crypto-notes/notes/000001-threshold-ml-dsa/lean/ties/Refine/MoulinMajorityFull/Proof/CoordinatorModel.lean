import Refine.MoulinMajorityFull.Proof.CoordinatorDrive
import Refine.MoulinMajorityFull.Proof.CoordinatorInquiry
/-! # A model of the coordinator in a batch or signing session, and of the calls of Session

Session follows the struct Coordinator of coordinator.rs on the game's values. Its steps are a job with the rounds
that it has received, and each step runs the job again from its start. model gives the calls as a Code, with the
game's selector as its plan. Where a call of the model fails, nothing is claimed of the code. Proof.CoordinatorInquiry
lists these states, and Modelled shows that no play meets them before it ends off or two points clash. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The end that the steps have reached: the batch is ready, or the signing session is over with these signatures. -/
inductive Turn | ready | signed (s : List Bytes)
/-- The coordinator in a batch or in a signing session. -/
structure Session (G : Setup) where
  /-- The task of the parties that send now, which a packed batch narrows to its signers at the commit point. -/
  (t : MoulinMajority.Task G)
  /-- What the steps start from. -/
  (job : Job G)
  /-- The rounds that the steps have received, oldest first. -/
  (tape : List Cargo := [])
  /-- Whether the steps can still run. -/
  (live : Bool := true)
  /-- The open round, with the messages that have come. -/
  (round : Option (Round G) := none)
  /-- The end that the steps have reached, until turn gives it. -/
  (done : Option Turn := none)
  /-- The ready batch: the state of the steps at its end, and the attempts that are left. -/
  (ready : Option (RunState G × ReadyBatch) := none)
  /-- Whether the messages of the open round get no reply. -/
  (last : Bool := false)
  /-- The number of rounds that have opened. -/
  (opened : ℕ := 0)
  /-- What a replay reads of a batch, up to the commit point. -/
  (log : Option (Log G) := none)
  /-- The disclosures that follow a failed test before the commit point. -/
  (inquiry : Option (Inquiry G) := none)
  /-- What has been found and not yet given out. -/
  (found : Told := {})
  /-- The parties that have complained or sent a malformed message, each once. -/
  (noted : List (Party G) := [])
  /-- Whether the run has failed. A signing session has a flag of its own, which does not raise its batch's. -/
  (failed : Bool := false)
  /-- The task on all parties of the batch, on which complaints are read. -/
  (whole : MoulinMajority.Task G := t)
/-- Adds what the tests of the steps found: more blamed parties, and a misfit, which replaces an older one. -/
def Told.join (y more : Told) : Told := { y with blamed := y.blamed ++ more.blamed, misfit := more.misfit.or y.misfit }
namespace Session
variable (K : Kem) (h : Session G)
/-- Opens the round that the steps wait for. It narrows the task to the signers if the round says so, and drops the log at
a round that no replay reads. -/
def board (b : Board G) : Session G := let t := if b.kept then h.t.afterCommit else h.t
  { h with t := t, last := b.last, log := if b.logged then h.log.map (·.open b.fields) else none, round := some (.new t b), opened := h.opened + 1 }
/-- Runs the steps on all received rounds and the new one, up to the next round or to their end, and says whether they
gave no error. It fails at a round that is not Sound or has another number, at a ready batch on another task, at an
error with more than 128 blamed parties, and at each other way to stop. -/
def runOn (c : Option Cargo) : Mo (Bool × Session G) := if ¬ h.live then pure (false, h) else do
  let tape := h.tape ++ c.toList
  let (e, l) ← onTape h.job.run (tape.map Cargo.got)
  let h := { h with tape := tape, live := false, found := match l.left with | some (some y) => h.found.join (unstow y) | _ => h.found }
  match l.out, e with
  | some (some y), _ => match (unstow y : Option (Board G)) with
    | some b => if b.Sound (if b.kept then h.t.afterCommit else h.t) ∧ h.opened = b.n then pure (true, { h with live := true }.board b) else failure
    | none => failure
  | none, .ok (.ok (.ready D p)) => if D.l.task = h.t then pure (true, { h with ready := some (D, p), done := some .ready }) else failure
  | none, .ok (.ok (.signed s)) => pure (true, { h with done := some (.signed s) })
  | none, .ok (.error _) => if h.found.blamed.length ≤ 128 then pure (false, h) else failure
  | _, _ => failure
/-- Where the run stands, after a first run of the steps if no round has opened yet. It gives none for an error, some none
while a round is open, and else the end, once. -/
def turn : Mo (Option (Option Turn) × Session G) := do
  let (ok, h) ← if h.opened = 0 ∧ h.live then h.runOn none else pure (true, h)
  pure (if ¬ ok then (none, h) else if h.round.isSome ∧ h.live then (some none, h) else (h.done.map some, { h with done := none }))
/-- The parties whose disclosure has not come, or else those whose message the open round lacks. -/
def owing : List (Party G) := match h.inquiry, h.round with
  | some I, _ => I.owing h.t | none, some F => F.owing h.t | none, none => []
/-- Forms the replies of a complete round and gives them once the steps have made their tests, or an empty list for a last
round, and is an error if the steps have ended. In a packed batch the test of the opened squares comes before the
steps. A failed test after round 1, with a log and no blamed party, opens the inquiry, and the model fails if that log
is not Whole. -/
def land (F : Round G) : Mo (Took × Session G) := if ¬ h.live then pure (.error, h) else do
  let c := F.b.cargo h.t F.m
  let replies := (F.b.readers h.t).map fun j => (G.point j, c.common, F.b.own h.t F.m j, h.opened)
  let own (L : Log G) (j : Party G) := if h.t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ h.t.parties then
    some (F.b.own h.t F.m j fun f => !(f matches .echo ..)) else none
  let (ok, h') ← if F.b.Squared h.t F.m then runOn { h with log := h.log.map fun L => L.landed c F.b.told (own L) } (some c)
    else pure (false, { h with live := false })
  let log := h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []
  if ok then pure (.replies (if h.last then [] else replies), h') else if ∃ L ∈ log, ¬ L.Whole h.t then failure else
  pure (.error, { h' with failed := true, log := none, inquiry := log.map ({ log := · }) })
/-- Ends the run on an answer of party j that is no message of the round, and notes a dispute pair or blames j. It gives
an error once all parties have answered or if no round is open, and none (NoRun) for a party that was noted before. -/
def note (j : Party G) (d : Bytes) : Option (Took × Session G) := if j ∈ h.noted then none else
  let h := { h with noted := h.noted ++ [j], live := false, done := none, ready := none, log := none, failed := true
                    found := blame h.whole j d h.found }
  some (match h.round with
    | none => (.error, h)
    | some F => let F := { F with taken := Function.update F.taken j true }
      if F.owing h.t = [] then (.error, { h with round := none }) else (.waits, { h with round := some F }))
/-- Takes the message of party j, and logs its hash less tags if j has a field in the round. A message that no round
awaits is an error that changes nothing, a malformed one is noted, and the last one of the round forms the replies. -/
def take (j : Party G) (d : Bytes) : Mo (Took × Session G) := match h.round with
  | none => pure (.error, h)
  | some F => match F.take h.t j d with
    | none => pure (.error, h)
    | some none => pure ((h.note j d).getD (.error, h))
    | some (some (p, F)) => do
      let log ← (if F.b.Awaits h.t j then h.log.mapM fun L => L.note j <$> compute (longHash (untagged p)) else pure h.log : Mo _)
      if F.owing h.t = [] then land { h with log := log, round := none } F else pure (.waits, { h with log := log, round := some F })
/-- Takes a disclosure. It gives none (NoRun) if no inquiry is open or the party has answered. -/
def takeDisclosure (j : Party G) (d : Bytes) : Option (Took × Session G) :=
  h.inquiry.bind fun I => (I.take h.t j d).map fun I => (.waits, { h with inquiry := some I })
/-- Takes a complaint, which counts as the party's disclosure if an inquiry is open. It gives none (NoRun) before the
first round, after the finding, after a failed test or a last reply (no round is open and nothing is noted), and for a
helper whose commit echo has come. -/
def takeComplaint (j : Party G) (d : Bytes) : Option (Took × Session G) :=
  if h.opened = 0 then none else if h.inquiry.isSome then h.takeDisclosure j d else
  if h.round.isNone ∧ h.noted = [] then none else
  if j ∉ h.t.signers ∧ ∃ F ∈ h.round, F.taken j ∧ j ∉ F.b.readers h.t then none else h.note j d
/-- Takes a complaint on a last reply at a ready batch. It gives none (NoRun) if the bytes give no dispute pair, or if
the batch has failed with nothing noted, which no play meets since a session's flag is a copy, and for a party that was
noted before. -/
def takeLast (j : Party G) (d : Bytes) : Option (Took × Session G) :=
  if h.noted = [] ∧ h.failed then none else if (blame h.whole j d {}).disputes = [] then none else h.note j d
/-- Ends the run and gives what it has shown, from the inquiry if one is open. If late is set, each party that still owes
an answer is silent. -/
def finding (late : Bool) : Mo (Told × Session G) := do
  let found ← h.inquiry.elim (pure h.found) (·.finding h.t K)
  pure ({ found with silent := found.silent ++ if late then h.owing.map G.point else [] },
    { h with failed := h.failed ∨ h.owing ≠ [], found := {}, inquiry := none, live := false, round := none, done := none
             ready := none, log := none, opened := 0 })
/-- The numbers of the attempts that a ready batch has left. -/
def attempts : List ℕ := h.ready.elim [] fun y => (List.range 32).filter (y.2.image · ≠ none)
/-- Forms a signing session on the attempts ts and the message m, spends these attempts, and gives the request. It gives
none unless the batch is ready and has not failed, and ts is a nonempty rising list of attempts that are left. -/
def sign (ts : List ℕ) (m : Bytes) : Mo (Option (Session G × Bytes) × Session G) := match h.ready with
  | none => pure (none, h)
  | some (D, p) => if h.failed ∨ ¬ (ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none) then pure (none, h) else do
    let dg ← compute (hashAt "sign" [D.l.digest, counted ts, m])
    let D' := { D with l := { D.l with digest := dg, start := D.l.n, attempts := ts.length }, past := [], kept := false }
    pure (some ({ t := h.t, job := .session D' p ts m, whole := h.whole }, encode [D.l.sid, counted ts, m]),
      { h with ready := some (D, { p with image := fun τ => if τ ∈ ts then none else p.image τ }) })

/-- The party of the present task with the index x. -/
def party (x : ℕ) : Option (Party G) := h.t.partyList.find? (G.point · = x)
/-- A call at the party with the index x. It is an error that changes nothing if the task has no such party or the call
gives none. -/
def onParty (x : ℕ) (call : Party G → Option (Took × Session G)) : Mo (Took × Session G) := pure (((h.party x).bind call).getD (.error, h))
/-- The model of Session::open: the session after its first turn, or none for an error. -/
def opening : Mo (Option (Session G)) := (fun y => y.1.map fun _ => y.2) <$> h.turn
/-- The calls of the model on indices, where out reads the outcome from the end that the steps reached. -/
def calls {O : Type} (out : Turn → Session G → Option O) : Calls Mo (Session G) O where
  take h x d := (h.party x).elim (pure (.error, h)) (h.take · d)
  complaint h x d := h.onParty x (h.takeComplaint · d)
  disclosure h x d := h.onParty x (h.takeDisclosure · d)
  asks h := pure h.inquiry.isSome
  owing h := pure (h.owing.map G.point)
  finding h late := h.finding K late
  advance h := (fun y => (y.1.bind fun | none => some none | some e => (out e y.2).map some, y.2)) <$> h.turn
end Session
/-- Opens a batch for the key on the parties with these indices, under the name that the report holds, and gives the
session and the task. It gives none for an empty set, and makes none of the code's tests on the files, the set or the
number of attempts. -/
def opens (key : KeyInfo) (committee report : Bytes) (points : List ℕ) (attempts : Size) (fresh : Bytes × Bytes) : Mo (Option (Session G × Bytes)) := do
  let S := (G.members key.committee).filter (G.point · ∈ points); let t : MoulinMajority.Task G := .batch S key attempts
  let i :: _ := t.partyList | pure none
  let T := MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t))
  let y ← compute do
    let A ← query (.ora (.a key.rho))
    hashAt "key" [List.ofFn key.rho, T, ← hashAt "image" [MoulinMajority.pack [(true, 1536)] (ofQ (nth (A.app fun n => (ofQ (nth key.t) n).2)))]]
  let parts := [version, le 1 (if attempts.slots = 0 then 2 else 4), le 1 attempts.attempts, ← compute (hashAt "cohort" [committee]), counted points,
    ((decodeParts report).getD []).getD 1 []] ++ (if attempts.slots = 0 then [] else [le 1 attempts.slots ++ le 1 attempts.signerCount]) ++ [y]
  let D : RunState G := { l := { bareLink t 0 i with parts := parts }, key := key, nu := fresh.1, dr := fresh.2 }
  (·.map (·, encode parts)) <$> ({ t := t, job := .batch D, log := some { parts := parts } } : Session G).opening
/-- The finding y as a finding of the game on the parties S. Its misfit holds the columns in a row. -/
def Told.found (y : Told) (S : List (Party G)) : Finding G where
  blamed := S.filter (G.point · ∈ y.blamed)
  disputes := y.disputes.map fun e => (S.filter fun j => G.point j = e.1 ∨ G.point j = e.2).toFinset
  silent := y.silent.filterMap fun x => S.find? (G.point · = x)
  misfit := y.misfit.map fun x j k => x.2.2[k]?.elim 0 fun c => let v := c.2.getD (S.idxOf j) 0; if c.1 then (0, v) else (v, 0)
/-- The finding lies on the indices x of a set, and its misfit on the signers w at degree f, with whole columns of reduced
values. A pair has two different ends, a silent party stands once, and blamed parties, pairs and columns number at
most 2^16 each. -/
structure Told.Fine (y : Told) (x : List ℕ) (f : ℕ) (w : List ℕ := x) : Prop where
  (names : y.blamed ⊆ x) (pairs : ∀ e ∈ y.disputes, e.1 ∈ x ∧ e.2 ∈ x ∧ e.1 ≠ e.2) (silent : y.silent ⊆ x ∧ y.silent.Nodup)
  (short : y.blamed.length ≤ 2 ^ 16 ∧ y.disputes.length ≤ 2 ^ 16)
  (misfit : ∀ m ∈ y.misfit, m.1 = w ∧ m.2.1 = f ∧ m.2.2.length ≤ 2 ^ 16 ∧ ∀ c ∈ m.2.2, c.2.length = w.length ∧ ∀ v ∈ c.2, v < modulus c.1)
/-- The model of the calls for one key. Its plan is the game's selector with the number of attempts and the last picked
set. No search of it stops, and it fails at a finding that is not Fine. -/
def model (K : Kem) (key : KeyInfo) : Code G Mo where
  B := Session G
  W := Session G
  R := Session G
  P := Selector G × ℕ × List (Party G)
  run := Session.calls K fun _ h => some h
  signs := Session.calls K fun e _ => match e with | .signed s => some s | .ready => none
  batch := opens key
  attempts h := pure h.attempts
  opens h n m := do
    let (some (w, o), h) ← h.sign (h.attempts.take n) m | pure (none, h)
    (fun y => (y.map (·, o), h)) <$> w.opening
  complaint h x d := pure (((h.party x).bind (h.takeLast · d)).elim (none, h) fun y => (some y.2.found, { y.2 with found := {} }))
  plan _ _ attempts := pure ({}, attempts, [])
  read _ p := p.1
  pick p z := let y := p.1.pick key.committee z
    pure (y.2.map fun S => (S.map G.point, if y.1.failed then 4 else p.2.1), y.1, p.2.1, y.2.getD [])
  widen p := let y := p.1.widen key.committee p.2.2; pure (y.1.map G.point, y.2)
  bounded _ := false
  note p y := let S := (p.1.widen key.committee p.2.2).1
    if y.Fine (S.map G.point) (G.f key.committee) (p.2.2.map G.point) then pure (p.1.note key.committee p.2.2 (y.found S), p.2) else failure
  signed p := pure ({ p.1 with failed := false }, p.2)
/-- A program on the oracles as moves of the game. The model draws nothing, so a draw is read as one fixed value of its
support. -/
def Orc.play : Orc α → Play G α
  | .ret a => .ret a
  | .draw p k => play (k p.support_nonempty.some)
  | .ask (.inl z) k => .ask (.inl (.ora z)) fun y => play (k y)
  | .ask (.inr f) k => .ask (.inl (.fn f)) fun y => play (k y)
/-- A call of the model in the host. Its oracle calls are moves, and a failure is broke. -/
def ofModel (p : Mo α) : Host G α := do
  let y ← game fun s => (·, s) <$> Orc.play p.run
  y.elim (throw Quit.broke) pure
end Refine.MoulinMajorityFull.Coordinator
