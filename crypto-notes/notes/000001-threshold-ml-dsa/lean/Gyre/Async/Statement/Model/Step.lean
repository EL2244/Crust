import Gyre.Async.Statement.Acts.All
/-! # The game

This module defines the actions of the adversary and one step of the game under an action. The adversary's action
decides every step. A step is one of the following:

- a process starts or stops;
- a process approves a task;
- a process takes a local act;
- a message arrives at a process;
- the adversary delivers a message of its own;
- a process reads an entry.

Corrupt parties take no steps, since the adversary forms their messages at delivery. The module also defines the flags
that switch off one rule each in these steps. -/

namespace Gyre.Async

namespace Flag
/-- Rule J1: a process draws 32 fresh bytes at its start, its life. Without the flag, the model gives a new process its
index as its life, which no other process shares. The flag lets the action name the life. -/
def lifeNotFresh : Flag := ⟨40⟩
/-- Rule R4: a frame counts only if it comes from the party at the sender's position. The flag drops this test. -/
def frameAnySender : Flag := ⟨41⟩
/-- Rule R4: a frame counts only under both lives that it lists. The flag drops this test. -/
def frameAnyLife : Flag := ⟨42⟩
/-- Rule R5: a process takes the first frame of each name that passes rule R4. The flag makes the process keep each frame
and read the newest. -/
def keepLast : Flag := ⟨43⟩
/-- Rule R1: an entry counts only if it is valid under the specification. The flag drops every validity test at once, so
it undoes no single clause. Each clause of the validity tests has its own flag or reason. -/
def readUntested : Flag := ⟨44⟩
/-- The assumption Few states that each committee that an honest process or client ever approves under `ns` has at most f
positions whose keys do not all belong to one honest party. The flag lets a process approve any committee. It
therefore drops every test of `Ctx.committeeOk`, Few's count among them. -/
def approveAnyCommittee : Flag := ⟨2300⟩
/-- The specification assumes that a frame between two honest parties is private and authentic. The adversary therefore
writes only the messages of corrupt parties. The flag lets it write a message in any party's name. -/
def injectAny : Flag := ⟨2308⟩
/-- The specification requires the counts of a committee to satisfy 2f + 1 ≤ T ≤ N. The flag lets a process approve a
committee whose threshold T lies below 2f + 1. -/
def committeeLowT : Flag := ⟨3800⟩
/-- The specification requires a committee to list N distinct parties. Rule R18 makes a process refuse a committee with
one key at two positions. The flag lets a process approve a committee that lists a party twice. -/
def committeeRepeats : Flag := ⟨3801⟩
end Flag

/-- An action of the adversary. Each step of the game carries out one action. -/
inductive Act (P A : Type) where
  /-- A new process of party `p` starts. The game uses `life` as the process's life only when the flag `lifeNotFresh` is on. -/
  | start (p : P) (life : ℕ)
  /-- The running process `pid` stops. -/
  | stop (pid : ℕ)
  /-- The running process `pid` approves the task `x`. -/
  | approve (pid : ℕ) (x : Task P A)
  /-- The running process `pid` takes the local act `a`. -/
  | loc (pid : ℕ) (a : Local P A)
  /-- The message at index `idx` of the network reaches the running process `pid`. -/
  | arrive (pid idx : ℕ)
  /-- The adversary delivers its own message `m` in the name of party `q` to the running process `pid`. -/
  | inject (pid : ℕ) (q : P) (m : Msg P A)
  /-- The running process `pid` reads the entry `e` as the next entry of the log `w`. -/
  | read (pid w : ℕ) (e : Entry P A)

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- Rule D6: the header in the frame that a dealer sends as dealer. It is `none` for any other payload. -/
def Pay.dealerHd : Pay P A → Option (Header P A)
  | .deal H .. => some H
  | _ => none

namespace Ctx

variable (c : Ctx K A P) (F : Faults)

/-- Rules R4 and R5: the facts that process `x` keeps of a frame from party `q`.

A frame counts only in a session that the process has joined and not erased. It must come from the party at the
sender's position, go to the process's own position, and carry both listed lives. A frame never counts from the
process's own position, which is its party's one position in an approved committee.

The process takes the first frame of each name that passes rule R4, whatever its body. The first frame of rule D6 from
a dealer fixes the process's header of that dealer. A later dealer frame with another header yields no fact. The
process keeps each valid statement of the sender, and the acts of box D read those that rule D8 names. Rules R5 and R8
take a frame under its name at once and leave each test of its body to its use, as the acts do here.

A statement that fails its test yields no fact. By an informal argument, this removes no run: only a corrupt sender
makes such a statement, and its hello also ends the wait of rule R4. The model leaves out the test that the plan gives
the name and the shape tests of rule R3, which only remove runs. A frame may arrive again at any time, which models
rule R14, and the caps of rule R14 only drop inputs. -/
def takeFrame (au : P → Signed P A → Bool) (x : Proc P A) (q : P) (fr : Frame P A) : List (Fact P A) :=
  if (c.live x fr.sid).any (fun y => decide (y.1 = fr.dst ∧ fr.src ≠ y.1)) &&
      (F .frameAnySender || decide (fr.sid.party fr.src = some q)) &&
      (F .frameAnyLife || decide (fr.sid.life fr.src = some fr.srcLife ∧ fr.sid.life fr.dst = some fr.dstLife)) then
    match fr.pay with
    | .stmt st => if stmtOk F au fr.sid st.b fr.src st then [.got fr.sid fr.src fr.pay] else []
    | pay =>
      if F .keepLast || (x.frame fr.sid fr.src pay.name).isNone then
        match pay.dealerHd with
        | some H =>
          if (x.firstHd fr.sid H.b fr.src).isNone then [.first fr.sid fr.src H, .got fr.sid fr.src pay]
          else if x.firstHd fr.sid H.b fr.src = some H then [.got fr.sid fr.src pay] else []
        | none => [.got fr.sid fr.src pay]
      else []
  else []

/-- The facts that process `x` keeps of a message from party `q`. Rule O3 tests a give. A process keeps acknowledgements
and endorsements only to form entries and to pass them on. In the game the adversary forms each entry, and each test
of a signature reads `au`. The process therefore keeps none of these objects. -/
def take (au : P → Signed P A → Bool) (x : Proc P A) (q : P) : Msg P A → List (Fact P A)
  | .frame fr => c.takeFrame F au x q fr
  | .give s j v => c.takeGive F x q s j v
  | .obj .. => []

/-- The assumption Few binds the committees that an honest process or client approves (rules R15 and B8). A client is a
process of an honest party that holds no position in any committee. A committee may be approved only if it passes
`Ctx.committeeOk`. Any other task may be approved. -/
def mayApprove : Task P A → Bool
  | .committee r => c.committeeOk r
  | _ => true

/-- A committee that passes each test of `Ctx.committeeOk` except the one that the flag `committeeRepeats` or
`committeeLowT` drops. It is false when both flags are off, and false for any task that is not a committee. -/
def looseCommittee : Task P A → Bool
  | .committee r => (F .committeeRepeats || F .committeeLowT) && (F .committeeRepeats || decide r.ps.Nodup) &&
      decide (3 ≤ r.n ∧ r.n ≤ 128) && decide (1 ≤ r.f ∧ r.t ≤ r.n) && (F .committeeLowT || decide (2 * r.f + 1 ≤ r.t)) &&
      decide (2 * r.n ≤ c.I.N) && decide ((r.ps.filter c.cor).length ≤ r.f)
  | _ => false

@[simp] theorem looseCommittee_none (y : Task P A) : c.looseCommittee Faults.none y = false := by
  cases y <;> rfl

/-- One step of the game under the action `a`. It returns `none` when the action is not allowed.

- A process of an honest party starts at any time, beside any other process of that party. A corrupt party starts no
process.
- A process approves a task only if `mayApprove` allows it, unless a flag loosens the test.
- A message reaches any running process of its receiving party, any number of times. The process keeps what passes its
tests and drops the rest.
- The adversary delivers a message of its own only in the name of a corrupt party.
- A process reads any entry that passes its validity test. -/
def step (a : Act P A) (s : State P A) : Option (State P A) :=
  match a with
  | .start p life =>
    if c.cor p then none
    else some { s with procs := s.procs ++ [⟨p, if F .lifeNotFresh then life else s.procs.length, true, fun _ => [], []⟩] }
  | .stop pid => (s.running pid).map fun x => { s with procs := s.procs.set pid { x with up := false } }
  | .approve pid y => (s.running pid).bind fun x =>
    if F .approveAnyCommittee || c.looseCommittee F y || c.mayApprove y then some (s.add pid x { facts := [.ok y] }) else none
  | .loc pid b => (s.running pid).bind fun x => (c.act F (c.auth s) x b).map fun r => s.add pid x r
  | .arrive pid idx => (s.running pid).bind fun x => (s.net[idx]?).bind fun y =>
    if y.x.1 = x.party then some (s.add pid x { facts := c.take F (c.auth s) x y.p y.x.2 }) else none
  | .inject pid q m => (s.running pid).bind fun x =>
    if F .injectAny || c.cor q then some (s.add pid x { facts := c.take F (c.auth s) x q m }) else none
  | .read pid w e => (s.running pid).bind fun x =>
    if F .readUntested || c.valid F (c.auth s) w (x.logs w) e then
      some { s with procs := s.procs.set pid { x with
        logs := fun w' => if w' = w then x.logs w ++ [e] else x.logs w' } }
    else none

/-- The states that the adversary reaches from `State.init` through a finite sequence of steps. Each step is an action
that `c.step` accepts under the flags `F`, where each flag switches one rule off. -/
def Reachable (s : State P A) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ act, c.step F act a = some b) State.init s

end Ctx

namespace State
variable (σ : State P A)
/-- Some honest process held the fact `y`. -/
def Had (y : Fact P A) : Prop := ∃ x ∈ σ.procs, y ∈ x.mem
/-- Some honest process joined the session `s`. -/
def Joined (s : Sid P A) : Prop := ∃ j sh, σ.Had (.joined s j sh)
/-- An honest process has sent the message `m` to party `q`. That is, the network record `σ.net` holds an item whose
content is `(q, m)`. -/
def Sent (q : P) (m : Msg P A) : Prop := ∃ y ∈ σ.net, y.x = (q, m)
/-- A process of the honest party `p` has signed `b`. That is, the signature record `σ.sigs` holds an item from `p` whose
content is `b`. -/
def SignedBy (p : P) (b : Signed P A) : Prop := ∃ y ∈ σ.sigs, y.p = p ∧ y.x = b
end State

end Gyre.Async
