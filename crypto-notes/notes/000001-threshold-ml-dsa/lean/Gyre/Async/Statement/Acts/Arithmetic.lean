import Gyre.Async.Statement.Acts.Base
import Gyre.Async.Statement.Model.Kings
/-! # The acts of boxes O, K, M and P

This module defines the acts of Open, Show, box K and box M, and the flags that switch off one of their rules. Each
act names its session `s` and, except for the fallback, its step `st`.

A member starts a step in a run with the act that makes its first points: `toKings`, `showPts`, `part` or `mulSend`.
That act passes the gate of rule R8 and records what the step reads. Rule R12 lets a member read a step's frames only
after it has started the step in that run. So each later act of the step reads that record, and the member's values as
king, echoes, checks and ends leave only after the gate. As a result, no act tests a frame of an attempt set before
the member holds the MSG that the attempt set serves, as rule R8 requires.

The adversary picks each act and its time. A wait in the specification therefore gives no protection, and the duty to
finish a step (rule R12) serves only progress. -/

namespace Gyre.Async

namespace Flag
/-- Rules O1 and M4 make each member decode the kings' values, and the coefficients form the column. The flag drops the
test that the kings' values lie on the columns. -/
def openAnyColumns : Flag := ⟨2313⟩
/-- Rule M1 makes member j add the sum of j^i z_i to its point of each v_g with g ≥ 1, fillers included. The flag adds
nothing. -/
def mulNoZeros : Flag := ⟨2400⟩
/-- Rule R7 lets a member hold a proof's hash once T members, itself among them, have echoed it. The flag accepts f + 1
echoes. -/
def proofHoldShort : Flag := ⟨2401⟩
/-- Rule P4 lets a member show its points of the ends once it holds the proof's hash. The flag shows them on the first
proof that the member took. -/
def endsUnheld : Flag := ⟨2402⟩
/-- Rule P4 lets a proof stand at a member only if that member holds its hash. The flag reads the first proof that the
member took. -/
def takeUnheld : Flag := ⟨2403⟩
/-- Rule P4 lets a proof stand at a member only if the member has decoded ends that meet at j. The flag drops this test. -/
def takeNoProduct : Flag := ⟨2404⟩
/-- Rule M3 requires that the vector with its bytes has the hash that the proof gives for k. The flag drops this test. -/
def takeNoHash : Flag := ⟨2405⟩
/-- Rule M3 requires that the weighted sum of the vector plus its last value equals the sum of k^g U_g. The flag drops
this test. -/
def takeNoSum : Flag := ⟨2406⟩
/-- The specification runs Multiply, which opens values v = x y - l, through boxes K and M. The flag lets a member send
its points of products by the plain Open. -/
def openProducts : Flag := ⟨2412⟩
/-- Rule R5 lets a process make each message only once. The flag lets a prover make its proof of box M again, on other
bytes. -/
def proveTwice : Flag := ⟨2413⟩
/-- Rule M3 makes a king take 2f + 1 vectors of the step's length. The flag drops the king's test that the vectors have
one length, and with it the length test of rule R3. -/
def takeAnyLength : Flag := ⟨2416⟩
/-- Rule R12 lets a member read a step's frames only after it has started the step in that run. Rule R8 lets its values as
king leave, to itself too, only once it holds each decision that the step reads. The flag drops the test of the start
in two places: where a king of rule O1 decodes, and where a member decodes kings' values, shown points or ends. The
other acts of a Multiply step read what the step reads, so the flag lets them take it from the gate of rule R8 instead
of from the start. -/
def readUnstarted : Flag := ⟨3860⟩
/-- The specification runs Multiply, which opens values v = x y - l, through boxes K and M. The flag lets a member send
its points of any step by Show. -/
def showProducts : Flag := ⟨3861⟩
/-- Rule R5 lets a process make each message only once. The flag lets a member make its points of a step of Open or Show
again. -/
def pointsTwice : Flag := ⟨3862⟩
/-- Rule R9 counts only distinct positions of one named committee, with one input per position. The flag drops the test
that the senders of a decoding, or the provers of rule M3, are distinct positions. -/
def decodeRepeats : Flag := ⟨3863⟩
/-- Rule R9 lets a decoding take only senders whose vectors have one length. The flag reads all vectors at the length of
one sender's vector, and cuts the others to that length or fills them with zeros. The test of rule R3 against the
plan's length then takes the place of rule R9, unless `decodeOffPlan` drops it too. -/
def decodeAnyLength : Flag := ⟨3864⟩
/-- Rule R3 drops an input unless its kind, fields, ranges, counts and length are those that the plan allows at its place.
The flag drops the length test at a decoding. It has an effect only together with `decodeAnyLength`. While the single
length of rule R9 stands, the game leaves out the test of rule R3 where the act names the length, which allows more
runs. -/
def decodeOffPlan : Flag := ⟨3966⟩
/-- Rule P4 makes a member echo the hash of j's first proof, whole. Rule R7 counts an echo only for the hash that it
carries. The flag counts each echo of a proof that has the same points U and masked values. -/
def proofHoldPart : Flag := ⟨3865⟩
/-- Rule M2 says that the proof holds the hashes, U_0 to U_f and the masked values. Rule R3 drops an input of other
lengths. The flag echoes a proof of box M of any form. -/
def echoAnyForm : Flag := ⟨3866⟩
/-- Rule M1 puts into the vector the member's point of the sum of k^g μ_g. Rule M2 makes U_g equal to j's point of μ_g
plus the weighted sum of its points of v_g. The flag puts 0 in place of each μ_g. -/
def mulNoMasks : Flag := ⟨3867⟩
/-- Rule M1 makes each prover draw its own uniform masks μ_0 to μ_f. The flag gives each prover the masks of position 1. -/
def masksShared : Flag := ⟨3868⟩
/-- Rule R11 lets the two runs of a step share their inputs x, y and l and nothing else. The flag takes the ν_i of rule K5
from the first run as the zero z_i of the second run. -/
def runsShareZeros : Flag := ⟨3869⟩
/-- Box P reads the forms at one place: at 0 for a dealer, and at its own position for any other prover. The flag reads
the ends of each prover at 0. -/
def endsAtZero : Flag := ⟨3872⟩
/-- Rule P4 has the plan give the masks to one step, run and position. A member shows its ends on challenges that it
computes with j's position. The flag computes the ends of each prover's proof with position 1. -/
def endsAnyPosition : Flag := ⟨3873⟩
/-- Rule R5 lets a process make each message only once, and never replaces what it signed, echoed or took. Box M keeps the
values taken in either run. The flag lets a member repeat several acts:
- act again as king of rule O1 or M3;
- echo or hold a proof again;
- show or decode ends again;
- take a step's values again by rule O1, O2 or M4. -/
def actAgain : Flag := ⟨3874⟩
/-- Rule K9 forbids a member to send a part that needs a key it lacks. The flag sends the part with 0 in place of the key. -/
def partLackingKey : Flag := ⟨3601⟩
/-- Rule R7 lets a member hold a digest once T members, itself among them, have echoed it. The flag accepts f + 1 echoes. -/
def digestHoldShort : Flag := ⟨3602⟩
/-- Rule K5 makes member j send all members its check once it holds the digest. The flag sends the check on the digest
that the member echoed. -/
def checkUnheld : Flag := ⟨3603⟩
/-- Rule R7 makes a member echo a digest once, to all members, with the hash that it computed on the first valid one. The
flag lets a member echo a digest again, on the sums that it keeps when it echoes. -/
def digestEchoAgain : Flag := ⟨3975⟩
/-- Rule K5 puts into a check the sum of j^i ν_i for i = 1 to f. The flag adds nothing. -/
def checkNoNu : Flag := ⟨3604⟩
/-- Rule K5 counts a check only under the digest that the reader holds. The flag drops this test. -/
def checkAnyDigest : Flag := ⟨3605⟩
/-- Rule K6 lets a member echo the proof only if the proof names the held digest. The flag drops this test. -/
def echoAnyDigest : Flag := ⟨3606⟩
/-- Rule K7 makes a member take the sums whose digest it holds. The flag takes the sums whose digest it echoed. -/
def takeSumsUnheld : Flag := ⟨3607⟩
/-- Rule K7 requires the weighted sum to be the value at 0 of a polynomial of degree 2f or less through the points U_j.
The flag drops this test. -/
def takeNoCheck : Flag := ⟨3608⟩
/-- Rule K7 makes a member read the checks of any 3f + 1 positions in a step that is not proved. The flag takes 2f + 1
positions in such a step. -/
def checksShort : Flag := ⟨3609⟩
/-- Rule K7 makes a member read, in a proved step, the checks of 2f + 1 positions whose proofs stand. The flag reads the
first check of each position. -/
def checkUnproved : Flag := ⟨3610⟩
/-- Rule K8 lets U_j, ν and the masks serve only one check per member in a step. The flag lets a member make its check
again. -/
def checkTwice : Flag := ⟨3611⟩
/-- Rule K1 makes each position h of the group send the king its point. The flag lets every member send a part. -/
def partOutsideGroup : Flag := ⟨3845⟩
/-- Rule K2 makes a pad read the key under i's counted header, and at l only a key that rule D7 or D14 lets it use. The
flag reads at l the key in the dealer's frame, without a test. -/
def padUntested : Flag := ⟨3846⟩
/-- Rule K3 makes the king add the 2f + 1 parts of each of its values. The flag does not wait for them, and a part that
the king lacks counts as 0. -/
def sumShort : Flag := ⟨3847⟩
/-- Rule K4 makes the call of H that gives the weights w_v hash the sums. The flag draws the weights of the check and of
the take from a call without the sums. -/
def weightsNoSums : Flag := ⟨3848⟩
/-- Rule R7 counts an echo of a digest only for the hash that it carries. The flag counts each echo of the step. -/
def digestAnyEcho : Flag := ⟨3849⟩
/-- Rule K6 makes the check also serve as a proof if DEAL 1 holds statements of at most 3f members. The flag echoes the
check as a proof in each step. -/
def proofInAnyStep : Flag := ⟨3850⟩
/-- Rule K7 requires the polynomial through the points U_j to have degree 2f or less. The flag drops the test of the
degree. -/
def takeAnyDegree : Flag := ⟨3851⟩
/-- Rule R9, applied to the checks of rule K7, counts only distinct positions of one named committee. The flag drops this
test. -/
def checksRepeat : Flag := ⟨3852⟩
end Flag

/-- An act of Open, Show, box K or box M. Each act names its session `s`, and each act except `fallback` names its step
`st`. The fields are:
- `js` lists the senders that a decoding or take reads;
- `m` is a number of values or of columns;
- `j` is a prover;
- `run` is 1 for the proof of rule K6 and 2 for the proof of rule M2. -/
inductive Calc (P A : Type) where
  /-- A member starts a step of Open by sending its points to the kings. This act passes the gate of rule R8. -/
  | toKings (s : Sid P A) (st : Step)
  /-- A king of rule O1 decodes the points of the senders `js`, for `m` values. -/
  | king (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ)
  /-- A member decodes the kings' values of the senders `js` and takes the step's values, with the columns `cols`. -/
  | opened (s : Sid P A) (st : Step) (js : List ℕ) (cols : List (List A))
  /-- A member starts a step of Show by showing its points. This act passes the gate of rule R8. -/
  | showPts (s : Sid P A) (st : Step)
  /-- A member decodes the points shown by the senders `js`, for `m` values. -/
  | showDec (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ)
  /-- A member starts a step of box K by sending its part to the king. This act passes the gate of rule R8. -/
  | part (s : Sid P A) (st : Step)
  /-- The king of a step of box K adds the parts that it received. -/
  | kingSum (s : Sid P A) (st : Step)
  /-- A member echoes the digest of a step of box K. -/
  | digestEcho (s : Sid P A) (st : Step)
  /-- A member comes to hold the digest of a step of box K. -/
  | digestHold (s : Sid P A) (st : Step)
  /-- A member sends its check in a step of box K. -/
  | check (s : Sid P A) (st : Step)
  /-- A member takes the sums of a step of box K, reading the senders `js`. -/
  | take (s : Sid P A) (st : Step) (js : List ℕ)
  /-- The fallback of session `s`. This is the only act that names no step. -/
  | fallback (s : Sid P A)
  /-- A member starts a step of box M by sending its vector. This act passes the gate of rule R8, and `salts` lists the
  salts that it uses. -/
  | mulSend (s : Sid P A) (st : Step) (salts : List ℕ)
  /-- A member echoes the hash of prover `j`'s proof in run `run`. -/
  | proofEcho (s : Sid P A) (st : Step) (run j : ℕ)
  /-- A member comes to hold the hash of prover `j`'s proof in run `run`. -/
  | proofHold (s : Sid P A) (st : Step) (run j : ℕ)
  /-- A member shows its points of the ends of prover `j`'s proof in run `run`. -/
  | endsShow (s : Sid P A) (st : Step) (run j : ℕ)
  /-- A member decodes the ends of prover `j`'s proof in run `run` from the senders `js`. -/
  | endsDec (s : Sid P A) (st : Step) (run j : ℕ) (js : List ℕ)
  /-- A king of rule M3 decodes the vectors of the senders `js`, for `m` values. -/
  | mulKing (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ)
  /-- A member takes the values of a step of box M from the senders `js`, with the columns `cols`. -/
  | mulTake (s : Sid P A) (st : Step) (js : List ℕ) (cols : List (List A))

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Proc

variable (x : Proc P A)

/-- Returns the public data that the process recorded when it started step `st` of session `s` in run `run`, or `none` if
it has not started it. By rule R12 every later act of the step reads this record. -/
def startedOn (s : Sid P A) (st : Step) (run : ℕ) : Option (Pub P A) :=
  x.mem.findSome? fun y => match y with
    | .used s' st' run' pub => if s' = s ∧ st' = st ∧ run' = run then some pub else none
    | _ => none

/-- Returns the digest of step `st` of session `s` that the process echoed under rule K4, or `none` if it has echoed none. -/
def echoedDigest (s : Sid P A) (st : Step) : Option (Digest P A) :=
  x.mem.findSome? fun y => match y with
    | .digestEchoed dg => if dg.sid = s ∧ dg.st = st then some dg else none
    | _ => none

/-- Tells whether the process has made its check or proof of step `st` of session `s` in run `run`. -/
def provedIn (s : Sid P A) (st : Step) (run : ℕ) : Bool :=
  x.mem.any fun y => match y with
    | .proved s' st' run' .. => decide (s' = s ∧ st' = st ∧ run' = run)
    | _ => false

/-- Returns the vector in the frame that the process kept from position `h` under the name `nm`. It covers the frame kinds
that carry a vector: points toward a king, values from a king, shown points, a part, sums and ends. For any other kind
it returns `none`. -/
def vecOf (s : Sid P A) (h : ℕ) (nm : Name) : Option (List A) :=
  (x.frame s h nm).bind fun pay => match pay with
    | .toKing _ xs | .fromKing _ _ xs | .shown _ xs | .part _ xs | .sums _ xs | .ends _ _ _ xs => some xs
    | _ => none

/-- Returns the first check (run 1) or proof (run 2) that the process took from prover `j` in step `st`. The process keeps
the check under the name 22 and the proof under the name 13. -/
def firstProof (s : Sid P A) (st : Step) (run j : ℕ) : Option (Proof P A) :=
  (x.frame s j (if run = 1 then 22 else 13, some st, run, 0)).bind fun pay => match pay with
    | .check _ pf | .proof _ pf => some pf
    | _ => none

/-- Tells whether the kept echo of position `h` on prover `j`'s proof, in step `st` and run `run`, names a proof with the
same points U and the same masked values as `pf`. -/
def echoesPart (s : Sid P A) (st : Step) (run j h : ℕ) (pf : Proof P A) : Bool :=
  (x.frame s h (14, some st, run, j)).any fun pay => match pay with
    | .proofEcho _ _ _ pf' => decide (pf'.ts = pf.ts ∧ pf'.masked = pf.masked)
    | _ => false

end Proc

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (x : Proc P A)

/-- Starts a step that opens by Open (rule O1). The member sends each member k its point of the sum of k^g v_g. The act
passes the gate of rule R8 and records what the step reads. It never applies to the step `give`, and it runs once per
step unless the flag `pointsTwice` is on. The flag `openProducts` lets it run in a step of any mode. Rule R12 treats a
step with no values, once the gate has fixed its shape, as taken without sending anything, so the act then records an
empty opening. The gate asks for the points of DEAL 1, and `actPart` explains why this test removes no run. -/
def actToKings (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.gate F x s st 1).bind fun pub =>
    let xs := c.stepVals F s pub st (c.stepPt F x s pub)
    if decide (st ≠ .give) && (F .openProducts || decide (c.modeOn F s pub st = .opn)) &&
        (F .pointsTwice || !x.usedStep s st 1) then
      some { facts := .used s st 1 pub ::
        if xs = [] then [.opened s st []] else toAll s y.1 fun k => .toKing st (kingVec s.f xs k) }
    else none

/-- Gives the length that the plan allows a vector under the name `nm` (rule R3), computed from what the process recorded
when it started the step in run 1. The length is one element per column for points toward a king (name 10, rule O1),
one element per value for shown points (rule O2), and three for the ends (name 15, rule P4). -/
def planLen (s : Sid P A) (nm : Name) : Option ℕ :=
  if nm.1 = 15 then some 3 else nm.2.1.bind fun st => (x.startedOn s st 1).map fun pub =>
    if nm.1 = 10 then (colsOf s.f (c.stepVals F s pub st (c.myPt x s))).length
    else (c.stepVals F s pub st (c.myPt x s)).length

/-- Tests the lengths of the vectors when the flag `decodeAnyLength` is on. One sender in `js` must have a vector of `m`
elements. Each sender's vector must also have the plan's length, unless the flag `decodeOffPlan` drops that test. With
all flags off the test is false. -/
def looseLengths (s : Sid P A) (nm : Name) (js : List ℕ) (m : ℕ) : Bool :=
  F .decodeAnyLength && js.any (fun h => decide (((x.vecOf s h nm).getD []).length = m)) &&
    (F .decodeOffPlan || js.all fun h => decide (c.planLen F x s nm = some ((x.vecOf s h nm).getD []).length))

/-- Tests rule R9 for the senders `js` under the name `nm`. The senders must be distinct positions, and there must be as
many as the quorum (2f + 1). The process must keep a frame of each sender under `nm`. The vectors of `m` elements must
lie on polynomials of degree at most f. The flags `decodeRepeats` and `decodeAnyDegree` drop the test of distinct
positions and the test of degree. When `looseLengths` holds, each vector is cut or padded with zeros to `m` elements. -/
def decodes (s : Sid P A) (nm : Name) (js : List ℕ) (m : ℕ) : Bool :=
  (F .decodeRepeats || positionSet s.n js) && decide (js.length = quorum F s) &&
    js.all (fun h => (x.vecOf s h nm).isSome) &&
    (F .decodeAnyDegree || c.onDeg s.f m js fun h =>
      if c.looseLengths F x s nm js m then (List.range m).map fun k => ((x.vecOf s h nm).getD []).getD k 0
      else (x.vecOf s h nm).getD [])

/-- Carries out the king's part of rule O1. The king decodes the vectors sent to it under name 10 and sends all members
the values at 0. The act needs the step started in run 1 (unless the flag `readUnstarted` is on), and it needs that
the king has not acted in the step (unless the flag `actAgain` is on). The act does not test that the step opens by
Open, which allows more runs. This is harmless: one of the 2f + 1 senders is honest, and an honest member sends such a
vector only in a step that opens by Open. -/
def actKing (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y =>
    if (F .readUnstarted || x.usedStep s st 1) && (F .actAgain || !x.has (.king s st 1)) &&
        c.decodes F x s (10, some st, 1, 0) js m then
      some { facts := .king s st 1 :: toAll s y.1 fun _ =>
        .fromKing st 1 (c.atZero s.f m js fun h => (x.vecOf s h (10, some st, 1, 0)).getD []) }
    else none

/-- Takes the opened values of a step from the kings' values under name 11. In run 1 (rule O1) the member decodes them,
and the coefficients form the column. In run 2 (rule M4) the member decodes them, and the coefficients form the
columns. By box M the values taken in either run stand, so the act runs only while the step has no opening.

The kings `js` must be distinct positions, and there must be as many as the quorum. Each column must have f + 1
coefficients. Each king's vector must equal the columns evaluated at that king. The flags `decodeRepeats`,
`decodeAnyDegree` and `openAnyColumns` drop these tests.

The act does not test the way in which the step opens, which allows more runs. One of the 2f + 1 kings is honest, and
an honest king sends such values only in a step of Open in run 1 and of Multiply in run 2. -/
def actOpened (s : Sid P A) (st : Step) (run : ℕ) (js : List ℕ) (cols : List (List A)) : Option (Res P A) :=
  (c.live x s).bind fun _ =>
    if (F .readUnstarted || x.usedStep s st run) && (F .actAgain || (x.openedAt s st).isNone) &&
        (F .decodeRepeats || positionSet s.n js) && decide (js.length = quorum F s) &&
        (F .decodeAnyDegree || cols.all fun col => decide (col.length = s.f + 1)) &&
        (F .openAnyColumns ||
          js.all fun k => decide (x.vecOf s k (11, some st, run, 0) = some (cols.map fun col => evalCol col k))) then
      some { facts := [.opened s st cols.flatten] }
    else none

/-- Starts a step whose values are shown (rule O2). The member sends all members its points. The act passes the gate of
rule R8 and records what the step reads, as in `actToKings`. It runs once per step unless the flag `pointsTwice` is
on. The flag `showProducts` lets it run in a step of any mode. A step with no values, once the gate has fixed its
shape, sends nothing and counts as taken (rule R12), so the act then records an empty opening. -/
def actShowPts (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.gate F x s st 1).bind fun pub =>
    let xs := c.stepVals F s pub st (c.stepPt F x s pub)
    if (F .showProducts || decide (c.modeOn F s pub st = .shw)) && (F .pointsTwice || !x.usedStep s st 1) then
      some { facts := .used s st 1 pub :: if xs = [] then [.opened s st []] else toAll s y.1 fun _ => .shown st xs }
    else none

/-- Decodes the shown points of a step (rule O2), read under name 16. The process keeps the decoded values padded with the
zeros that an Open would add, so that later steps read one form. -/
def actShowDec (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ =>
    if (F .readUnstarted || x.usedStep s st 1) && (F .actAgain || (x.openedAt s st).isNone) &&
        c.decodes F x s (16, some st, 1, 0) js m then
      some { facts := [.opened s st
        (padded s.f (c.atZero s.f m js fun h => (x.vecOf s h (16, some st, 1, 0)).getD []))] }
    else none

/-- Gives the positions of the counted dealers of DEAL 1, in position order. Box K numbers these m' dealers from 0 in this
order. -/
def dealersOn (s : Sid P A) (pub : Pub P A) : List ℕ := (counted F s 1 pub.deal).map (·.1)

/-- Gives the number of values in the list of step `st` at the process's point. -/
def listLen (s : Sid P A) (pub : Pub P A) (st : Step) : ℕ := (c.stepVals F s pub st (c.myPt x s)).length

/-- Gives the value k_l(0) that the process, at position `j`, holds for the pad between positions `y.1` < `y.2` (rule K2).
The pad reads the key under the counted header of dealer `y.1` in DEAL 1. If the process is that dealer, it reads the
key that it dealt for `y.2` under that header. Otherwise it reads a key that rule D7 or rule D14 lets it use. With the
flag `padUntested` on, it takes the key from any kept DEAL frame of `y.1` instead. -/
def keyHere (s : Sid P A) (pub : Pub P A) (j : ℕ) (y : ℕ × ℕ) : Option A :=
  ((counted F s 1 pub.deal).lookup y.1).bind fun H =>
    if y.1 = j then ((x.dealtAt s 1).filter fun z => decide (z.2 = H)).map fun z => (keyOf z.1 y.2).headD 0
    else if F .padUntested then (x.frame s y.1 (1, none, 1, 0)).bind fun pay => match pay with
      | .deal _ key _ => some (key.headD 0)
      | _ => none
    else ((x.goodOn s y.1 H).map fun z => z.1.headD 0).or (x.keyedOn s y.1 H)

/-- Tells whether the member at position `j` has each key that its parts toward king `k` read. -/
def hasKeys (s : Sid P A) (pub : Pub P A) (j k : ℕ) : Bool :=
  (padPairs F s.f (dealersOn F s pub) k j).all fun y => (keyHere F x s pub j y).isSome

/-- Starts a Multiply step by box K (rules K1, K2 and K9). The member sends its parts to each king in whose group it sits,
and it keeps its own parts as king in memory. It sends no part that needs a key it lacks (unless the flag
`partLackingKey` is on). It falls back once a step that it starts needs a key of rule K2 that it lacks. Once it has
fallen back, it starts no step with values by this act.

Rule R12 treats a step with no values, once rule R8 has fixed its shape, as taken without sending anything. So a
member passes a Multiply step with no values even after it has fallen back, and without DEAL 2. The act still passes
the gate, which asks for the points of DEAL 1. This removes no run that a claim reads, since each later step with
values asks for these points too. -/
def actPart (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.gate F x s st 1).bind fun pub =>
    let xs := c.stepVals F s pub st (c.myPt x s)
    let ds := dealersOn F s pub
    let ks := (kings ds xs.length).filter fun k => F .partOutsideGroup || decide (y.1 ∈ groupIn F s.f ds k)
    let pay := fun k => Pay.part st
      (c.partVals F s st ds k y.1 xs fun i l => (keyHere F x s pub y.1 (i, l)).getD 0)
    if decide (c.modeOn F s pub st = .mul) && !x.usedStep s st 1 && (decide (xs = []) || !x.has (.fellBack s)) then
      some { facts := .used s st 1 pub :: (if xs = [] then [.opened s st []] else []) ++
        ((ks.filter fun k => F .partLackingKey || hasKeys F x s pub y.1 k).map fun k =>
          if k = y.1 then .got s y.1 (pay k) else .made s k (pay k)) ++
        if ks.all (hasKeys F x s pub y.1) then [] else [.fellBack s] }
    else none

/-- Returns the public data of a Multiply step with values that the process started in run `run`. With the flag
`readUnstarted` on, the process reads the step through the gate instead, without having started it. -/
def mulOn (s : Sid P A) (st : Step) (run : ℕ) : Option (Pub P A) :=
  (if F .readUnstarted then c.gate F x s st run else x.startedOn s st run).filter fun pub =>
    decide (c.modeOn F s pub st = .mul ∧ c.listLen F x s pub st ≠ 0)

/-- Tells whether the process keeps a frame under the name `nm` from each position `h` in `hs`, with a vector of length
`len h`. -/
def hasVecs (s : Sid P A) (nm : Name) (hs : List ℕ) (len : ℕ → ℕ) : Bool :=
  hs.all fun h => (x.vecOf s h nm).any fun v => decide (v.length = len h)

/-- Carries out rule K3 in a Multiply step. The king adds the 2f + 1 parts of each of its values, its own among them, and
sends all members the sums. The act needs that the process is a king of the step and has not acted as king in it. It
also needs a part of the right length from each member of its group under name 19; the flag `sumShort` drops this
test. -/
def actKingSum (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st 1).bind fun pub =>
    let ds := dealersOn F s pub
    let len := (kingVals ds (c.listLen F x s pub st) y.1).length
    if decide (y.1 ∈ kings ds (c.listLen F x s pub st)) && !x.has (.king s st 1) &&
        (F .sumShort || hasVecs x s (19, some st, 1, 0) (groupIn F s.f ds y.1) fun _ => len) then
      some { facts := .king s st 1 :: toAll s y.1 fun _ =>
        .sums st (sumParts (groupIn F s.f ds y.1) len fun h => (x.vecOf s h (19, some st, 1, 0)).getD []) }
    else none

/-- Carries out rule K4. A member that has the sums of every king under name 20 calls H on the session, DEAL 1's hash, the
step and these sums. It then echoes the digest to all members under rule R7. A member echoes only once; the flag
`digestEchoAgain` drops this test. -/
def actDigestEcho (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st 1).bind fun pub =>
    let ds := dealersOn F s pub
    let len := c.listLen F x s pub st
    let dg : Digest P A := ⟨s, pub.deal, st, joinSums ds len fun k => (x.vecOf s k (20, some st, 1, 0)).getD []⟩
    if (F .digestEchoAgain || (x.echoedDigest s st).isNone) &&
        hasVecs x s (20, some st, 1, 0) (kings ds len) fun k => (kingVals ds len k).length then
      some { facts := .digestEchoed dg :: toAll s y.1 fun _ => .digest dg }
    else none

/-- Rule R7 for a digest: a live member holds the digest `dg` that it has echoed for step `st` once at least threshold T
(`s.t`) members have echoed `dg`. The act counts an echo only from the member that sent it and only for the digest it
carries, and it fires only while the member holds no digest for the step. The flag `digestHoldShort` lowers the count
to f + 1, and the flag `digestAnyEcho` counts any echo frame of the step, whatever digest it names. -/
def actDigestHold (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun _ => (x.echoedDigest s st).bind fun dg =>
    if (x.heldDigest s st).isNone && decide ((if F .digestHoldShort then s.f + 1 else s.t) ≤
        (s.members.filter fun h => if F .digestAnyEcho then (x.frame s h (21, some st, 1, 0)).isSome
          else x.has (.got s h (.digest dg))).length) then
      some { facts := [.digestHeld dg] }
    else none

/-- Rule K4: the digest whose call gives the weights. It is the digest `dg` itself. Only under the flag `weightsNoSums`
are its sums dropped. -/
def weighed (dg : Digest P A) : Digest P A := if F .weightsNoSums then { dg with sums := [] } else dg

/-- Rules K5 and K6: once a live member holds the digest of step `st`, it sends all members its check. The check is also
its proof if the step is proved. The act records the proof as the member's proof for the step in run 1. Rule K8: the
member makes one check a step, unless the flag `checkTwice` is on. The flags `checkUnheld`, `checkNoNu` and
`weightsNoSums` let it use a digest it has only echoed, drop the values ν, or drop the sums from the weights. -/
def actCheck (s : Sid P A) (st : Step) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st 1).bind fun pub =>
    (if F .checkUnheld then x.echoedDigest s st else x.heldDigest s st).bind fun dg =>
      let pf := if F .checkNoNu then c.mkCheck s (c.shapeOn F s pub) pub st y.1 dg
          (weighted (c.digestW dg) (c.stepVals F s pub st (c.myPt x s))) (c.wires F s pub (c.myPt x s))
        else if F .weightsNoSums then c.mkCheck s (c.shapeOn F s pub) pub st y.1 dg
          (c.chkOn F s pub st y.1 (weighed F dg) (c.myPt x s)) (c.wires F s pub (c.myPt x s))
        else c.checkOn F s pub st y.1 dg (c.myPt x s)
      if F .checkTwice || !x.provedIn s st 1 then
        some { facts := .proved s st 1 y.1 pf :: toAll s y.1 fun _ => .check st pf }
      else none

/-- Rule P4: the proof of position `j` in run `run` stands at a member if the member holds its hash and has decoded ends
`e` that meet at `j`, that is, `e 0 * e 1 = e 2`. The result is the held proof. The flag `takeUnheld` uses the first
proof received instead of the held one, and the flag `takeNoProduct` drops the test on the ends. -/
def stands (s : Sid P A) (st : Step) (run j : ℕ) : Option (Proof P A) :=
  (if F .takeUnheld then x.firstProof s st run j else x.heldProof s st run j).filter fun _ =>
    F .takeNoProduct || (x.endsAt s st run j).any fun e => decide (e.getD 0 0 * e.getD 1 0 = e.getD 2 0)

/-- Rule K7: the check of position `j` that a take reads under the digest `dg`. If the step is proved, it is a check whose
proof stands; otherwise it is the first check of `j`. Rule K5: the check counts only if it names the digest `dg` that
the reader holds. It must also carry exactly one point. The flags `checkUnproved` and `checkAnyDigest` switch off the
first and second of these tests. -/
def checkOf (s : Sid P A) (st : Step) (proved : Bool) (dg : Digest P A) (j : ℕ) : Option (Proof P A) :=
  (if proved && !F .checkUnproved then stands F x s st 1 j else x.firstProof s st 1 j).filter fun pf =>
    (F .checkAnyDigest || decide (pf.dg = some dg)) && decide (pf.ts.length = 1)

/-- Rule K7: a live member takes the sums of the digest `dg` that it holds for step `st` under three conditions. First,
the points of the checks from positions `js` lie on a polynomial of degree at most 2f. Second, the value of that
polynomial at 0 equals the sum of the weights w_v times the values v of `dg`. Third, `js` lists distinct positions, 2f
+ 1 of them if the step is proved (checks read by `checkOf`) and 3f + 1 otherwise. The member must not have opened the
step yet. The act records the taken sums and each taken check. It also records the opening of the step, with the sums
padded by the zeros that an OPEN would add. -/
def actTake (s : Sid P A) (st : Step) (js : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ => (c.mulOn F x s st 1).bind fun pub =>
    (if F .takeSumsUnheld then x.echoedDigest s st else x.heldDigest s st).bind fun dg =>
      let proved := (c.shapeOn F s pub).proved
      (js.mapM fun j => (checkOf F x s st proved dg j).map fun pf => (j, pf)).bind fun zs =>
        let vec := fun j => ((zs.lookup j).map (·.ts)).getD []
        if (x.openedAt s st).isNone && (F .checksRepeat || positionSet s.n js) &&
            decide (js.length = if proved || F .checksShort then 2 * s.f + 1 else 3 * s.f + 1) &&
            (F .takeNoCheck || ((F .takeAnyDegree || c.onDeg (2 * s.f) 1 js vec) &&
              decide (c.atZero (2 * s.f) 1 js vec = [weighted (c.digestW (weighed F dg)) dg.sums]))) then
          some { facts := .tookSums dg :: .opened s st (padded s.f dg.sums) ::
            zs.map fun z => .tookCheck s st z.1 z.2 }
        else none

/-- Rule K9: a live member falls back for the rest of session `s`, once. The specification names three causes: a key of
rule K2 that a started step needs and the member lacks; an elapsed wait on a step of box K that the member has not
taken; and a taken frame of a later dealing or of box M. `actPart` covers the first cause. For the other two, the
model lets a member fall back at any time and never forces it, which allows more runs than the specification. -/
def actFallback (s : Sid P A) : Option (Res P A) :=
  (c.live x s).bind fun _ => if !x.has (.fellBack s) then some { facts := [.fellBack s] } else none

/-- Rules R3 and K6: the proof has the form that the plan gives it. In run 1, the step must be proved, and the proof
carries no hashes and exactly one point. It must also name the digest that the member holds, since a member echoes a
proof only under that digest. In run 2, the proof names no digest and carries N hashes (`s.n`) and the f + 1 values
U_0 to U_f. The test leaves out the count of the masked values, which the forms of the ends read whole, so the model
allows more runs. Each clause but the run 1 test on hashes and points has a flag that switches it off. -/
def proofForm (s : Sid P A) (pub : Pub P A) (st : Step) (run : ℕ) (pf : Proof P A) : Bool :=
  if run = 1 then (F .proofInAnyStep || (c.shapeOn F s pub).proved) && decide (pf.hashes = [] ∧ pf.ts.length = 1) &&
    (F .echoAnyDigest || (x.heldDigest s st).any fun dg => decide (pf.dg = some dg))
  else F .echoAnyForm || decide (pf.dg = none ∧ pf.hashes.length = s.n ∧ pf.ts.length = s.f + 1)

/-- Rule P4: a live member echoes the hash of the first proof of position `j` in run `run`, whole, to all members, if the
proof has the form of `proofForm`. Rule R7: it does so once for each step, run and prover, unless the flag `actAgain`
is on. -/
def actProofEcho (s : Sid P A) (st : Step) (run j : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st run).bind fun pub => (x.firstProof s st run j).bind fun pf =>
    if c.proofForm F x s pub st run pf && (F .actAgain || !(x.mem.any fun z => match z with
        | .proofEchoed s' st' run' j' _ => decide (s' = s ∧ st' = st ∧ run' = run ∧ j' = j)
        | _ => false)) then
      some { facts := .proofEchoed s st run j pf :: toAll s y.1 fun _ => .proofEcho st run j pf }
    else none

/-- Rule R7 for a proof: a live member holds the hash of the first proof of position `j` in run `run` if it has echoed
that proof itself and at least threshold T (`s.t`) members have echoed it to it. It does this once for each step, run
and prover. The flags `holdUnechoed`, `proofHoldShort` and `proofHoldPart` drop the member's own echo, lower the count
to f + 1, or count partial echoes. -/
def actProofHold (s : Sid P A) (st : Step) (run j : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ => (x.firstProof s st run j).bind fun pf =>
    if (F .holdUnechoed || x.has (.proofEchoed s st run j pf)) && (F .actAgain || (x.heldProof s st run j).isNone) &&
        decide ((if F .proofHoldShort then s.f + 1 else s.t) ≤
          (s.members.filter fun h => F .proofHoldPart && x.echoesPart s st run j h pf ||
            x.has (.got s h (.proofEcho st run j pf))).length) then
      some { facts := [.proofHeld s st run j pf] }
    else none

/-- Rule P4: once a live member holds the hash of the proof of position `j`, it sends all members its points of the ends.
It computes these points on challenges derived from the position of `j`. It sends them once for each prover and run,
unless the flag `actAgain` is on. The flag `endsUnheld` uses the first proof instead of the held one, and the flag
`endsAnyPosition` computes the challenges with position 1. -/
def actEndsShow (s : Sid P A) (st : Step) (run j : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st run).bind fun pub =>
    (if F .endsUnheld then x.firstProof s st run j else x.heldProof s st run j).bind fun pf =>
      if F .actAgain || !(x.mem.any fun z => match z with
          | .endsOn s' st' run' j' _ => decide (s' = s ∧ st' = st ∧ run' = run ∧ j' = j)
          | _ => false) then
        some { facts := .endsOn s st run j pf :: toAll s y.1 fun _ =>
          .ends st run j (c.endsOn F s pub st run (if F .endsAnyPosition then 1 else j) pf (c.myPt x s)) }
      else none

/-- Rule P4: a member that has started the step in this run decodes the points of the ends of prover `j`, received from
positions `js`. It decodes them as for any sent points and evaluates the three polynomials at position `j` with
`atPosition`. It records the result once for each prover and run. The flag `endsAtZero` evaluates them at 0 instead. -/
def actEndsDec (s : Sid P A) (st : Step) (run j : ℕ) (js : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ =>
    if (F .readUnstarted || x.usedStep s st run) && (F .actAgain || (x.endsAt s st run j).isNone) &&
        c.decodes F x s (15, some st, run, j) js 3 then
      some { facts := [.ends s st run j (c.atPosition s.f 3 js (fun h => (x.vecOf s h (15, some st, run, j)).getD [])
        (if F .endsAtZero then 0 else j))] }
    else none

/-- The parameters `c` with the values ν_i of rule K5 in place of each zero z_i of rule M1. The flag `runsShareZeros` uses
these parameters. -/
def zerosFromNu : Ctx K A P :=
  { c with circ := { c.circ with zero := fun s ys st _ _ i => c.circ.nu s (.first ys) st i } }

/-- Box M, rules M1 and M2: a live member that has fallen back and passes the gate for step `st` in run 2 runs this box on
the step once. It sends each king k its vector together with fresh bytes `salts` (entry k - 1) that k alone gets. It
sends all members its proof. The act names these bytes, as it names the keys of a dealer. The specification runs the
box on a step only if the member has not taken its values or has taken a frame of this box for it. The model drops
that test, which allows more runs. Rule R12: a step with no values sends nothing and counts as taken; the act records
an empty opening if the step has none. -/
def actMulSend (s : Sid P A) (st : Step) (salts : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.gate F x s st 2).bind fun pub =>
    let xs := c.stepVals F s pub st (c.myPt x s)
    let cols := if F .mulNoZeros then colsOf s.f xs
      else if F .runsShareZeros then c.zerosFromNu.mulCols s (c.shapes F s pub.deals) st y.1 xs
        (c.wires F s pub (c.myPt x s))
      else c.colsOn F s pub st y.1 (c.myPt x s)
    let ms := if F .mulNoMasks then List.replicate (s.f + 1) 0
      else c.masksOn F s pub st (if F .masksShared then 1 else y.1) (c.myPt x s)
    let pf := c.mkProof s (c.shapes F s pub.deals) pub st y.1 cols ms (c.wires F s pub (c.myPt x s)) salts
    if (F .mulUnfallen || x.has (.fellBack s)) && (F .proveTwice || !x.provedIn s st 2) then
      some { facts := .used s st 2 pub :: .proved s st 2 y.1 pf ::
        if xs = [] then (if (x.openedAt s st).isNone then [.opened s st []] else []) else
          toAll s y.1 (fun k => .mulVec st (vecFor cols ms k) (salts.getD (k - 1) 0)) ++
            toAll s y.1 fun _ => .proof st pf }
    else none

/-- Rule M3: king `k` takes the vector of position `j` for step `st` under four conditions. The proof of `j` must stand in
run 2. The vector must have `m` columns plus a last value. The proof's hash entry for `k` must match the vector with
its bytes. Finally, the weighted sum of the `m` columns plus the last value must equal the sum of k^g U_g. The weights
read the DEALs `D`. The result is the proof and the vector. Each test has a flag that switches it off. -/
def takeVec (s : Sid P A) (st : Step) (k : ℕ) (D : List (Stmts P A)) (m j : ℕ) : Option (Proof P A × List A) :=
  (x.frame s j (12, some st, 2, 0)).bind fun pay => match pay with
    | .mulVec _ xs salt => (stands F x s st 2 j).bind fun pf =>
      if (F .takeAnyLength || decide (xs.length = m + 1)) &&
          (F .takeNoHash || decide (pf.hashes[k - 1]? = some (xs, salt))) &&
          (F .takeNoSum ||
            decide (weighted (c.weight s D st j pf.hashes) xs.dropLast + xs.getLastD 0 = evalCol pf.ts k)) then
        some (pf, xs) else none
    | _ => none

/-- Rule M3: from taken vectors of distinct positions `js`, as many as `quorum` gives (2f + 1 in the specification), the
live king interpolates each of the `m` columns at 0 and sends these values to all members. It does this once a step,
unless the flag `actAgain` is on, and records each vector it took. The model takes vectors of any one length `m`,
which allows more runs than the specification. -/
def actMulKing (s : Sid P A) (st : Step) (js : List ℕ) (m : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.mulOn F x s st 2).bind fun pub =>
    (js.mapM fun j => (c.takeVec F x s st y.1 pub.deals m j).map fun z => (j, z)).bind fun zs =>
      if (F .actAgain || !x.has (.king s st 2)) && (F .decodeRepeats || positionSet s.n js) &&
          decide (js.length = quorum F s) then
        some { facts := .king s st 2 :: (zs.map fun z => .took s st z.1 y.1 pub.deals z.2.1 z.2.2) ++
          toAll s y.1 fun _ => .fromKing st 2 ((List.range m).map fun g =>
            c.I.interp js (fun h => ((zs.lookup h).map fun z => z.2.getD g 0).getD 0) 0) }
      else none

/-- One act of boxes O, K, M and P, dispatched to the act it names. No act reads a signature: the signature test `_au` is
unused. -/
def actCalc (_au : P → Signed P A → Bool) (x : Proc P A) : Calc P A → Option (Res P A)
  | .toKings s st => c.actToKings F x s st
  | .king s st js m => c.actKing F x s st js m
  | .opened s st js cols => c.actOpened F x s st 1 js cols
  | .showPts s st => c.actShowPts F x s st
  | .showDec s st js m => c.actShowDec F x s st js m
  | .part s st => c.actPart F x s st
  | .kingSum s st => c.actKingSum F x s st
  | .digestEcho s st => c.actDigestEcho F x s st
  | .digestHold s st => c.actDigestHold F x s st
  | .check s st => c.actCheck F x s st
  | .take s st js => c.actTake F x s st js
  | .fallback s => c.actFallback x s
  | .mulSend s st salts => c.actMulSend F x s st salts
  | .proofEcho s st run j => c.actProofEcho F x s st run j
  | .proofHold s st run j => c.actProofHold F x s st run j
  | .endsShow s st run j => c.actEndsShow F x s st run j
  | .endsDec s st run j js => c.actEndsDec F x s st run j js
  | .mulKing s st js m => c.actMulKing F x s st js m
  | .mulTake s st js cols => c.actOpened F x s st 2 js cols

end Ctx

end Gyre.Async
