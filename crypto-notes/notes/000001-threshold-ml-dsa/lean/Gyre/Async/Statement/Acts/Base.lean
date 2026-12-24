import Gyre.Async.Statement.Model.Arithmetic
import Gyre.Async.Statement.Model.Attempts
import Gyre.Async.Statement.Model.State
/-! # Joining, echoing, holding, sending and the gate of rule R8

This module defines the acts of box J (joining a session) and box E (echoes), the hold of rule R7, the sending of rule
R4, and the gate of rule R8. It also defines the flags that switch off single tests of these rules.

Each act tests a guard on the process's memory and logs. If the guard passes, the act returns the facts and frames
that the process adds. The adversary picks which act runs and when it runs. A wait in the specification is therefore
no guard: the model only demands that an act not run before its guard holds.

The gate of rule R8 gives the decisions (DEAL, MSG and FIX) that a member may use, which are the held ones. The
modules of the other boxes read this gate. -/

namespace Gyre.Async

namespace Flag
/-- Rule J4 lets a process join only if the list names a life that it drew at its party's position. This flag drops the
test of the life. -/
def joinAnyLife : Flag := ⟨20⟩
/-- Rule J4 lets a process join only if it approves the task. This flag drops that test. -/
def joinUnapproved : Flag := ⟨21⟩
/-- Rule E2 lets a member echo a MSG only if it approves the message with its context under the output's key. This flag
drops that test. -/
def echoUnapproved : Flag := ⟨25⟩
/-- Rule R7 lets a member hold a hash once T members, itself among them, have echoed it. This flag asks for only T − 1
echoes of a decision. -/
def holdShort : Flag := ⟨26⟩
/-- Rule R8 makes DEAL mean the held DEAL. This flag takes the DEAL on the log instead. -/
def noDealGate : Flag := ⟨27⟩
/-- Rules R8 and C2 make MSG mean the held MSG. This flag takes the MSG on the log instead. -/
def noMsgGate : Flag := ⟨28⟩
/-- Rule R8 makes FIX mean the held FIX. This flag takes the FIX on the log instead. -/
def noFixGate : Flag := ⟨29⟩
/-- Rule R9 decodes from 2f + 1 senders. This flag takes 2f senders at every decoding, in `decodes` and `actOpened`. It
also takes 2f at the count of taken vectors of rule M3, in `actMulKing`. -/
def decodeShort : Flag := ⟨30⟩
/-- The specification makes a frame between two honest parties private and authentic. This flag also sends each frame to
every party of the committee. -/
def sendAnyParty : Flag := ⟨2302⟩
/-- Rule J5 requires the process to hold the output whose hash the OPEN names (rule S7). This flag drops that part of the
test. -/
def joinUnheld : Flag := ⟨2305⟩
/-- Rule J4 requires the list to name, at the position of the process's party, a life that the process drew. This flag
lets the process join at the position whose listed life is its own, whatever party holds that position. -/
def joinAnyPosition : Flag := ⟨2309⟩
/-- Rule R9 requires the senders' vectors to lie on polynomials of degree f or less in every coordinate. This flag drops
the test of `onDeg`, which also requires all vectors to have one length. It also lets a column that a member reads
from kings' values have any count of coefficients. -/
def decodeAnyDegree : Flag := ⟨2312⟩
/-- Rule R8 lets points leave only once the member has each point that the step reads. This flag drops that test. -/
def gateWithoutPoints : Flag := ⟨2314⟩
/-- Rule R8 lets points leave only once the member has each such point and taken value. This flag lets a step run with no
taken value, and without a wait for one. -/
def gateWithoutValues : Flag := ⟨2328⟩
/-- Rule J5 requires the output of a signing session to have a key. This flag drops that test. -/
def signBlank : Flag := ⟨3504⟩
/-- Rule J4 requires the session's number to lie above the number of each session that the process has joined in this
line. This flag drops that test. -/
def joinBelowMark : Flag := ⟨3505⟩
/-- Rule J5 requires the process's share at the output to pass rule S8. This flag drops that test. -/
def joinAnyShare : Flag := ⟨3506⟩
/-- Rule R7 lets a member hold a decision or a proof once T members, itself among them, have echoed it. This flag drops
the test of the member's own echo. -/
def holdUnechoed : Flag := ⟨3507⟩
/-- Rule R4 lets a member send another member only an empty hello until it has taken a frame of this session from that
member under its listed life. This flag sends each frame without this wait. -/
def sendUngreeted : Flag := ⟨3508⟩
/-- Rule D12 counts a dealing by the statements of DEAL alone. This flag lets a member also count the statements that
reached it in frames. -/
def countOwnView : Flag := ⟨3836⟩
/-- Rule X2 makes the output's values read the first d + 1 counted dealers of DEAL 1 in position order. This flag reads
them in the order in which the member got points of their dealings, in its steps of Open, Show and Give. -/
def keyByArrival : Flag := ⟨3968⟩
/-- Rule R15 makes an approval cover a task only while each committee that the rule lists is approved. This flag lets a
process join on the approval of the task alone. -/
def taskAnyCommittee : Flag := ⟨3802⟩
/-- Rules E2 and R15 require a member to approve the message under the output's key. This flag accepts an approval of the
message under any key. -/
def echoAnyKey : Flag := ⟨3804⟩
/-- Rule R7 counts an echo only for the hash that it carries. This flag counts each echo under the decision's name,
whatever it carries. -/
def echoAnyHash : Flag := ⟨3805⟩
/-- Rule R7 lets a member hold a decision once T members have echoed it. This flag counts the echoes from all positions of
the session (`positions`), not only from its members. -/
def holdAnyPosition : Flag := ⟨3806⟩
/-- Box M runs for each Multiply step whose inputs the member has. This flag opens the gate of this second run to every
step. -/
def secondRunAnyStep : Flag := ⟨3807⟩
/-- Rule J4 lets a process join only an open session. This flag drops the test that the process's log holds the session
open. -/
def joinClosed : Flag := ⟨3809⟩
/-- A member runs box M only if it holds the DEALs that give box M's values. In this run a step reads DEAL 1, DEAL 2 and,
if rule X3 calls for it, DEAL 3. This flag runs the box on DEAL 1 and DEAL 2 if the member holds both, and else on
DEAL 1 alone. It thus removes the need for DEAL 2 and for DEAL 3 at once. -/
def mulDealsShort : Flag := ⟨3870⟩
/-- Rule K9 lets a member deal dealing 2 only after it falls back. Rule X3 lets it deal dealing 3 only if DEAL 2 yields
fewer values than box M needs. Only a member that has fallen back runs box M. This flag drops these three tests. -/
def mulUnfallen : Flag := ⟨3871⟩
/-- Rule R8 lets points leave only once the member has each such point and taken value. This flag lets the member read the
vector of a frame of Show in place of the value, for a step that it has not taken. -/
def readShown : Flag := ⟨3811⟩
/-- The specification says that a member with no result starts no later step of the plan and no Give. This flag drops that
test. -/
def runNoResult : Flag := ⟨3877⟩
/-- The specification opens ω and t only when a resharing starts from a blank output. This flag runs these openings in
every resharing. -/
def openKeyed : Flag := ⟨3878⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (x : Proc P A)

/-- The share with which the process joins the session at position `j` (rule J5). In signing and resharing, the process
must hold the output whose hash the OPEN names (rule S7), with a share there that passes rule S8. In signing, that
output must also have a key. The result is that share. In key generation the session has no output, and the result is
the empty share. The output's committee is the session's (rule J2), so `j` is the position that rule S8 reads. -/
def shareFor (s : Sid P A) (j : ℕ) : Option (Share A) :=
  match s.out with
  | none => some []
  | some o => (c.readShare x.party o j).filter fun sh => (F .joinUnheld || x.has (.holds o)) &&
      (F .joinAnyShare || c.sharePass F o j sh) &&
      (F .signBlank || decide (s.hd.kind ≠ .sign) || o.body.key.isSome)

/-- The test of rule J4 on the session's number. It holds when the session's number lies above the number of each session
that the process has joined in the same line. -/
def aboveMark (s : Sid P A) : Bool :=
  x.mem.all fun y => match y with
    | .joined s' .. => decide (c.line s' = c.line s → s'.hd.num < s.hd.num)
    | _ => true

/-- The act by which a process joins a session (rules J4, J5 and the hello of J6). The process must find its position, and
it must have a share for that position by `shareFor`. It joins only if the session is open, the list names a life that
it drew at its party's position, and it approves the task. The session's number must also lie above each that it has
joined in this line. On joining, the process records the fact `joined` and sends each other member a hello. The hello
waits for no frame (rule R4). The dealing of rule J6 is a separate act. The model leaves out the order of joining of
rule L6, since that order only removes runs. -/
def actJoin (s : Sid P A) : Option (Res P A) :=
  (if F .joinAnyPosition then some (s.hd.lives.idxOf (some x.life) + 1) else positionIn s.committee x.party).bind fun j =>
    (c.shareFor F x s j).bind fun sh =>
      if (F .joinClosed || c.current x s) && (F .joinAnyLife || decide (s.life j = some x.life)) &&
          (F .joinUnapproved || if F .taskAnyCommittee then x.has (.ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target))
            else x.approvesTask s) && (F .joinBelowMark || c.aboveMark x s) then
        some { facts := [.joined s j sh]
               posts := (s.members.filter fun l => decide (l ≠ j)).filterMap fun l => framed s j l .hello }
      else none

/-- The act by which a member echoes a decision (rules E1, E2 and R7). A member echoes each DEAL b, MSG j and FIX of its
session, from the first valid one on its log. It echoes a MSG only if it approves the message with its context under
the output's key. It echoes each decision once, to all members, and records that it has echoed it. -/
def actEcho (s : Sid P A) (k : Dec) : Option (Res P A) :=
  (c.live x s).bind fun y => (Log.decision (if F .echoAgain then (x.lg s).reverse else x.lg s) s k).bind fun e =>
    if (F .echoAgain || !(x.mem.any fun z => match z with
          | .echoed e' => decide (e'.dec = some (s, k))
          | _ => false)) &&
        (match e with
          | .msg _ _ m => F .echoUnapproved ||
            if F .echoAnyKey then x.mem.any fun z => match z with
              | .ok (.msg _ m') => decide (m' = m)
              | _ => false
            else s.key.any fun key => x.has (.ok (.msg key m))
          | _ => true) then
      some { facts := .echoed e :: toAll s y.1 fun _ => .echo e }
    else none

/-- The act by which a member holds a decision (rule R7). The member holds the hash once T members, itself among them,
have echoed it. An echo counts only under the echo's name and for the hash that it carries. The act runs only if the
member holds no decision of this kind yet. -/
def actHold (s : Sid P A) (k : Dec) : Option (Res P A) :=
  (c.live x s).bind fun _ => ((x.lg s).decision s k).bind fun e =>
    if (F .holdUnechoed || x.has (.echoed e)) && (x.heldDec s k).isNone &&
        decide ((if F .holdShort then s.t - 1 else s.t) ≤
          ((if F .holdAnyPosition then s.positions else s.members).filter fun h =>
            if F .echoAnyHash then (x.frame s h (Pay.echo e).name).isSome else x.has (.got s h (.echo e))).length) then
      some { facts := [.held e] }
    else none

/-- The act by which a process sends a frame that it has made (rules R4 and R5). A process makes each message once. It
sends a member only an empty hello until it has taken a frame of this session from that member under its listed life.
Frames that it owes that member wait, and leave once it has taken such a frame. Rule J6 says the same of each deal
frame. The act sends each made frame at most once. -/
def actSend (s : Sid P A) (l : ℕ) (pay : Pay P A) : Option (Res P A) :=
  (c.live x s).bind fun y =>
    if x.has (.made s l pay) && !x.has (.sent s l pay) && (F .sendUngreeted || !(x.frames s l).isEmpty) then
      some { facts := [.sent s l pay]
             posts := (framed s y.1 l pay).toList ++
               if F .sendAnyParty then (framed s y.1 l pay).toList.flatMap fun z => toParties s s.positions z.2 else [] }
    else none

/-- The decision of kind `k` that rule R8 lets a member use. By rule R8, DEAL, MSG and FIX are a session's decisions, and
these words mean the held ones unless the specification says the log's. The result is the held decision, or the one on
the log when the flag `g` is on. -/
def gateDec (g : Flag) (s : Sid P A) (k : Dec) : Option (Entry P A) :=
  if F g then (x.lg s).decision s k else x.heldDec s k

/-- The statements of the DEAL `b` that rule R8 lets a member read. -/
def gateDeal (s : Sid P A) (b : ℕ) : Option (Stmts P A) :=
  (gateDec F x .noDealGate s (.deal b)).bind fun e => match e with
    | .deal _ _ sts =>
      some (if F .countOwnView then (s.members.flatMap fun h => (x.stmts s b h).map (h, ·)) ++ sts else sts)
    | _ => none

/-- The message of the MSG with index `j` that rule R8 lets a member read. -/
def gateMsg (s : Sid P A) (j : ℕ) : Option ℕ :=
  (gateDec F x .noMsgGate s (.msg j)).bind fun e => match e with
    | .msg _ _ m => some m
    | _ => none

/-- The acknowledgements of the FIX that rule R8 lets a member read. With the flag `g` on, it reads the FIX on the log
instead of the held one. -/
def gateFix (g : Flag) (s : Sid P A) : Option (Acks A) :=
  (gateDec F x g s .fix).bind fun e => match e with
    | .fix _ acks => some acks
    | _ => none

/-- Gives DEAL 1 to k of session `s` as the process holds them, or none if the process lacks one of them. -/
def heldDeals (s : Sid P A) (k : ℕ) : Option (List (Stmts P A)) := (List.range' 1 k).mapM (gateDeal F x s)

/-- Gives the shapes of the held DEAL 1 to b − 1, which dealing b reads. Call 0 of rule D5 hashes the hashes of DEAL 1 to
b − 1. The plan reads only the OPEN and the DEALs (rule R11). Each DEAL here is the held one (rule R8). -/
def prevFor (s : Sid P A) (b : ℕ) : Option (List Shape) := (heldDeals F x s (b - 1)).map (c.shapes F s)

/-- Gives the DEALs that a run of a step reads. In box K, run 1 of a step reads DEAL 1 alone. In box M, run 2 of a step
reads DEAL 1, DEAL 2 and, if rule X3 calls for it, DEAL 3. The code reads DEAL 3 when the circuit gives a nonzero
number of rows for the shapes of DEAL 1 and DEAL 2. A step of Open, Show or Give has run 1 alone. Under the flag
`mulDealsShort`, run 2 reads DEAL 1 and DEAL 2, or DEAL 1 alone if the process lacks DEAL 2. -/
def dealsFor (s : Sid P A) (run : ℕ) : Option (List (Stmts P A)) :=
  if run = 1 then heldDeals F x s 1
  else if F .mulDealsShort then (heldDeals F x s 2).or (heldDeals F x s 1)
  else (heldDeals F x s 2).bind fun ds => if c.circ.rows s (c.shapes F s ds) = 0 then some ds else heldDeals F x s 3

/-- Gives the process with the vector of each Show frame (certificate entry) of session `s` counted as a value of its
step, placed after the values that the process took. Only the flag `readShown` reads it. -/
def withShown (s : Sid P A) : Proc P A :=
  { x with mem := x.mem ++ x.mem.filterMap fun y => match y with
      | .got s' _ (.shown st xs) => if s' = s then some (.opened s st xs) else none
      | _ => none }

/-- Applies rule R8 to the process's own points. It gives the decisions and taken values that a step reads in a run.
`c.needs` gives the steps whose values the step reads or that fix its shape. For a step of an attempt set, it also
gives the index of the MSG that the attempt set serves, once the member has settled each earlier attempt set (rules C1
to C3). A step that needs MSGs reads the held MSG 1 up to that index. A step that needs a FIX reads the held FIX. The
flag `gateWithoutValues` drops the values. The flag `readShown` reads the values from `withShown`. -/
def pubFor (s : Sid P A) (st : Step) (run : ℕ) : Option (Pub P A) :=
  (c.dealsFor F x s run).bind fun ds =>
    (c.needs F s (.first (c.shapes F s ds)) (gateMsg F x s)
        (if F .gateWithoutValues then fun _ => some [] else (if F .readShown then withShown x s else x).openedAt s)
        st).bind fun z =>
      ((if F .readShown then withShown x s else x).openedAll s (if F .gateWithoutValues then [] else z.2)).bind fun vals =>
        match st.needs with
        | none => some ⟨ds, [], none, vals⟩
        | some .msg => ((List.range' 1 z.1).mapM (gateMsg F x s)).map fun ms => ⟨ds, ms, none, vals⟩
        | some .fix => (gateFix F x .noFixGate s).map fun acks => ⟨ds, [], some acks, vals⟩

/-- Tests whether the step belongs to session `s` under the DEAL 1 that `pub` names. The test holds if the step is a step
of the session's shape, or if it is Give in a session that is not a signing session. The flag `runPastCount` also
admits every step with an attempt number in a signing session. The flag `openKeyed` also admits the steps rho and pub
in a resharing session. -/
def hasStep (s : Sid P A) (pub : Pub P A) (st : Step) : Bool :=
  decide (st ∈ c.steps s (c.shapeOn F s pub) ∨ (st = .give ∧ s.hd.kind ≠ .sign)) ||
    (F .runPastCount && decide (st.attemptNo ≠ none ∧ s.hd.kind = .sign)) ||
    (F .openKeyed && decide ((st = .rho ∨ st = .pub) ∧ s.hd.kind = .reshare))

theorem hasStep_none (s : Sid P A) (pub : Pub P A) (st : Step) : c.hasStep Faults.none s pub st =
    decide (st ∈ c.steps s (c.shapeOn Faults.none s pub) ∨ (st = .give ∧ s.hd.kind ≠ .sign)) := by
  simp only [hasStep, Faults.none, Bool.false_and, Bool.or_false]

/-- Tests whether the step runs on the values that it reads, as the specification lists. The flag `runNoResult` skips the
test. -/
def runsOn (s : Sid P A) (pub : Pub P A) (st : Step) : Bool :=
  F .runNoResult || c.circ.runs s (c.shapeOn F s pub) pub.vals st

/-- Gives the public input of a step in a run once rule R8 lets the member act. Under rule R8, a member's points, proofs,
echoes of digests and proofs, ends and values as king leave the member, to itself too, only once it holds each
decision that the step reads or that fixes its shape, and has each such point and taken value. Under rules X1 and D13,
the member must also have points of every counted dealing under its counted header. The step must belong to the
session (`hasStep`) and run on its values (`runsOn`). Only a Multiply step has a second run. The flag
`secondRunAnyStep` lifts this limit, and the flag `gateWithoutPoints` drops the test of points.

The test of points asks for more than rule R8 where a step reads fewer dealings than the DEALs of the run count. This
happens in box M before the points of dealing 3 arrive, and in the steps rho and pub, which read the first d + 1
dealers of rule X2. An informal argument shows that this removes no run that a claim reads. The adversary can bring
the member these points before the step, and the step then sends the same values. An honest dealer's own frame gives
the points. For a corrupt dealer, the forwards behind T dones give f + 1 leaves (rule D11). A rebuild then gives the
points. Otherwise the helps of f + 1 positions with goods and the relays of 2f + 1 members give them, and the corrupt
members among these send true values (rules D14 to D16). These frames show only a corrupt dealer's values. The bans
that they cause (rule D9) can come after the session's goods, which read no step, and a later session can list new
processes. A helper or relayer must hold the DEAL. The adversary may write the held DEAL on its log in place of
another. -/
def gate (s : Sid P A) (st : Step) (run : ℕ) : Option (Pub P A) :=
  (c.pubFor F x s st run).filter fun pub => c.hasStep F s pub st && c.runsOn F s pub st &&
    (F .secondRunAnyStep || decide (run = 1 ∨ (run = 2 ∧ c.modeOn F s pub st = .mul))) &&
    (F .gateWithoutPoints || (countedAll F s pub.deals).all fun D => D.all fun d => (x.ptsOn s d.1 d.2).isSome)

/-- Lists the counted dealers of the DEAL 1 that `pub` names, in the order in which the process got points of their
dealings in session `s` under a header of dealing 1. Only the flag `keyByArrival` reads it. -/
def arrived (s : Sid P A) (pub : Pub P A) : Counted P A :=
  (x.mem.reverse.filterMap fun y => match y with
    | .pts s' i H _ => if s' = s ∧ H.b = 1 then some i else none
    | _ => none).eraseDups.filterMap fun i => ((counted F s 1 pub.deal).lookup i).map (i, ·)

/-- Gives the points that the process reads in a step of Open, Show or Give, which are its own points. Under the flag
`keyByArrival`, each share of chunk k reads as the sum of rule X2 over the dealers in the order of `arrived`. The sum
of rule X2 in position order gives the process's own value back, since the weights of a Lagrange sum at 0 add up to 1. -/
def stepPt (s : Sid P A) (pub : Pub P A) : ℕ → Header P A → Val → A :=
  if F .keyByArrival then fun i H v => match v with
    | .share k => c.wire F s (c.shapes F s pub.deals) [arrived F x s pub] (c.myPt x s) (.key k)
    | v => c.myPt x s i H v
  else c.myPt x s

theorem stepPt_none (s : Sid P A) (pub : Pub P A) : c.stepPt Faults.none x s pub = c.myPt x s := rfl

/-- Gives the number of senders in a decoding (rule R9), which is 2f + 1. The flag `decodeShort` lowers it to 2f. -/
def quorum (s : Sid P A) : ℕ := if F .decodeShort then 2 * s.f else 2 * s.f + 1

end Ctx

end Gyre.Async
