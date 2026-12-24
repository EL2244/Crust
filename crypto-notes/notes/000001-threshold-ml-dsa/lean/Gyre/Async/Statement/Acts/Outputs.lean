import Gyre.Async.Statement.Acts.Base
/-! # The acts of Give and box S

These acts model rules O3, S1, S4 and S7. `takeGive` models the test that rule O3 makes on a give that arrives.
Gyre.Async.Statement.Model.Outputs holds the test of rule S2, the choice of the revealed positions in rule S3, the
output that rule S4 builds and the read of rule S8. Gyre.Async.Statement.Model.Log holds the test of rule S5. Rule S6
needs no act, since an output stands for its own hash. `au` says whether the signature of a party passes. -/

namespace Gyre.Async

namespace Flag
/-- Rule S7: a process holds an output only on endorsements from f + 1 positions of one committee. The flag takes f in
place of f + 1. -/
def holdOutShort : Flag := ⟨33⟩
/-- Rule O3: a process at position j takes gives only while it approves its task. The flag drops this test. -/
def giveUnapproved : Flag := ⟨45⟩
/-- Rule O3: each member sends party j its points. The flag also sends them to every party of the committee. -/
def giveAnyParty : Flag := ⟨2304⟩
/-- Rule S1: a process encrypts its share and openings by adding to their bytes, bit by bit, a pad from H on its storage
seed. The flag signs the share and openings without the pad. -/
def ackUnencrypted : Flag := ⟨2311⟩
/-- Rules S7 and R6: an endorsement counts only if its signature holds. The flag drops the test of the signatures. -/
def holdOutUnsigned : Flag := ⟨2327⟩
/-- Rule S7: the endorsements come from positions of one committee that the process approves. The flag drops the test of
the approval. -/
def holdOutUnapproved : Flag := ⟨2414⟩
/-- Rule O3: a member sends its points until its log has FIX. The flag drops this test. -/
def giveAfterFix : Flag := ⟨3880⟩
/-- Rule O3: a process at position j drops a give on an OPEN that it has not read. It takes gives for use only while its
own log holds the session open. The flag drops this test. -/
def giveClosed : Flag := ⟨3881⟩
/-- Rule R4 says that the receiver of a give and the sender of an acknowledgement sit in the target. The receiver of a
give sits at the position that the give names. The flag drops this test. It also drops the test that the sender sits
in the committee of the session. A decoding still reads the give of each position under the party at that position.
The flag `giveAnySender` undoes that. -/
def giveAnyPosition : Flag := ⟨3882⟩
/-- Rule O3: a process keeps the first give of each position. The flag keeps each give and reads the newest. -/
def giveKeepLast : Flag := ⟨3883⟩
/-- Rule S1: a process encrypts its share and openings once per sid. The flag lets it decode again, and so encrypt again. -/
def decodeTwice : Flag := ⟨3884⟩
/-- Rules O3 and R9: each count is of distinct positions of one named committee. The flag drops the test that the senders
of the gives are distinct. -/
def giveRepeats : Flag := ⟨3885⟩
/-- Rule O3: a process at position j decodes among the members of the session. The flag drops the test that the senders
are members. -/
def giveNonMembers : Flag := ⟨3886⟩
/-- Rule O3: a process at position j decodes with the f of the committee of the session. The flag also lets it decode with
the f′ of the target. -/
def decodeTargetF : Flag := ⟨3887⟩
/-- Rule S1: only a process that decodes its share with binary openings encrypts them. The flag drops this test. -/
def ackNotBinary : Flag := ⟨3888⟩
/-- Rule S4: a member builds the output only if it has all its own taken values of steps 3 and 4 of the signing steps in
the specification. The flag builds the output with no values in place of those that the member lacks. -/
def endorseEarly : Flag := ⟨3890⟩
/-- Rules S7 and R9: each count is of distinct positions of one named committee. The flag drops the test that the signers
of the endorsements are distinct. -/
def holdOutRepeats : Flag := ⟨3892⟩
/-- Rule S7: the count of endorsements is f + 1, with the f of that committee. The flag takes the f of the committee that
the sid of the output names. -/
def holdOutSessionF : Flag := ⟨3893⟩
/-- Rule R4: a give counts only from the party at the position of the sender. The flag lets the newest kept give, from any
party, count for each position whose party has given nothing. -/
def giveAnySender : Flag := ⟨3896⟩
/-- Rule S7: the endorsements come from positions of one committee. The flag counts at position j the endorsement of the
party at position j of any committee that the process approves. -/
def holdOutPooled : Flag := ⟨3897⟩
/-- Rule S7: the endorsements are on the sid and hash of the output. The flag keeps the sid and drops the hash in one
case. It counts endorsements on the output that has the same sid and fields but a t that is 1 lower. -/
def holdOutOtherHash : Flag := ⟨3898⟩
end Flag

/-- An act of Give or box S. `j` is a position of the target, `js` lists senders or signers, and `r` is the committee of
rule S7. -/
inductive OutAct (P A : Type) where
  /-- Rule O3: the process sends its points to the party at position `j` of the target. -/
  | give (s : Sid P A) (j : ℕ)
  /-- Rule O3: the process decodes the gives of the senders at the positions `js`. -/
  | decode (s : Sid P A) (js : List ℕ)
  /-- Rule S1: the process signs and sends its acknowledgement. -/
  | ack (s : Sid P A)
  /-- Rule S4: the process builds the output, then signs and sends its endorsement. -/
  | endorse (s : Sid P A)
  /-- Rule S7: the process holds the output `o` on endorsements from the positions `js` of the committee `r`. -/
  | holdOut (o : Out P A) (r : Committee P) (js : List ℕ)

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (au : P → Signed P A → Bool) (x : Proc P A)

/-- Rule O3: each member sends party j its points until its log has FIX. The points leave under the gate of rule R8. This
gate also models the rule of the specification that a member with no result starts no Give. A member whose party sits
at position j keeps its own points here, also after FIX. Each give of an honest party leaves by this act. This models
the rule that a process counts its own points only as a member under rule R8. -/
def actGive (s : Sid P A) (j : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ => (c.gate F x s .give 1).bind fun pub => (s.party' j).bind fun q =>
    let v := c.giveVals F s pub j (c.stepPt F x s pub)
    let own : List (Fact P A) := if q = x.party ∧ (x.givenBy q s).isNone then [.given q s v] else []
    if F .giveAfterFix || decide (q = x.party) || ((x.lg s).decision s .fix).isNone then
      some { facts := .used s .give 1 pub :: own,
             posts := (q, .give s j v) :: if F .giveAnyParty then toParties s s.positions (.give s j v) else [] }
    else none

/-- Rule O3: what the process keeps of a give from party `q`. A process at position j drops a give on an OPEN that it has
not read. It takes gives for use only while its own log holds the session open and it approves its task, and it keeps
the first give of each position.

Rule R4: the receiver of a give sits in the target, and the act also tests that `q` sits in the committee of the
session. Rule R4 says that a frame never counts from its own party. It also says that gives, acknowledgements and
endorsements do not count as frames of a member. The model lets a process take a give that a member of its own party
sent, which allows the runs of both readings.

A give needs no life of the target, and the model leaves out the test of the life of the sender (`Msg`). Rule O3 keeps
a give that fails only the test of the open log or of approval, and tests it whole again when the process decodes. A
give may arrive again at any time, so the adversary brings it then. `actDecode` makes neither test, which allows more
runs. -/
def takeGive (q : P) (s : Sid P A) (j : ℕ) (v : Share A) : List (Fact P A) :=
  if (F .giveClosed || c.current x s) && (F .giveAnyPosition || decide (s.party' j = some x.party ∧ q ∈ s.committee.ps)) &&
      (F .giveUnapproved || x.approvesTask s) && (F .giveKeepLast || (x.givenBy q s).isNone) then [.given q s v]
  else []

/-- The newest give that the process keeps in the session, from any party. Only the flag `giveAnySender` reads it. -/
def newestGive (s : Sid P A) : Option (Share A) :=
  x.mem.findSome? fun y => match y with
    | .given _ s' v => if s' = s then some v else none
    | _ => none

/-- The points that the process keeps from the party at position `h`, as one vector. The vector is empty if the process
keeps none. A give names no position of its sender, so this read models the rule R4 that a give counts only from the
party at the position of the sender. With the flag `giveAnySender`, the read falls back to `newestGive`. -/
def givenVec (s : Sid P A) (h : ℕ) : List A :=
  ((((s.party h).bind fun q => x.givenBy q s).or (if F .giveAnySender then newestGive x s else none)).map flat).getD []

/-- Rule O3: the count f with which a process decodes the gives of the senders `js`, which is the f of the committee of
the session. With the flag `decodeTargetF` and 2f′ + 1 senders, the count is the f′ of the target. -/
def giveDeg (s : Sid P A) (js : List ℕ) : ℕ :=
  if F .decodeTargetF && decide (js.length = 2 * s.f' + 1) then s.f' else s.f

/-- Rule O3: a process at position j decodes among the members of the session, with the f of the committee of the session.
Rule R9: it takes 2f + 1 senders whose vectors have one length and lie on polynomials of degree f or less in every
coordinate. The length is that of the plan, two values per chunk (rule R3). The process decodes once (rule R5), and
rule R8 leaves the decoding of a target free of the gate. -/
def actDecode (s : Sid P A) (js : List ℕ) : Option (Res P A) :=
  if (F .decodeTwice || (x.decodedAt s).isNone) && (F .giveRepeats || decide js.Nodup) &&
      (F .giveNonMembers || js.all fun j => decide (j ∈ s.members)) &&
      (decide (js.length = quorum F s) || (F .decodeTargetF && decide (js.length = 2 * s.f' + 1))) &&
      (F .decodeAnyDegree || c.onDeg (giveDeg F s js) (2 * s.chunks') js (givenVec F x s)) then
    some { facts :=
      [.decoded s (pairsAt (c.atZero (giveDeg F s js) (2 * s.chunks') js (givenVec F x s)) 0 s.chunks')] }
  else none

/-- Rules S1 and S4: the process signs an acknowledgement or an endorsement once (rule R5), keeps it, and sends it to the
members. The adversary may pass a signed object on at any time, so the model leaves out the resending after each wait
in rule S1. -/
def signObj (s : Sid P A) (b : Signed P A) : Option (Res P A) :=
  if x.has (.obj x.party b) then none
  else some { facts := [.obj x.party b], sigs := [b], posts := toParties s s.members (.obj x.party b) }

/-- Rule S1: a process that decodes its share with binary openings encrypts them, once per sid. It signs the sid, its
position, the fresh bytes and the encrypted share. The process decodes once per sid, so its life stands for the 32
fresh bytes. -/
def actAck (s : Sid P A) : Option (Res P A) :=
  (positionIn s.hd.target x.party).bind fun j => (x.decodedAt s).bind fun v =>
    if F .ackNotBinary || binaryOpenings v then
      signObj x s (.ack s x.life (if F .ackUnencrypted then v else c.encryptShare x.party s j x.life v))
    else none

/-- Rule S4: all the own taken values of the process in steps 3 and 4 of the signing steps in the specification. These are
the values of the step `coms`. In a resharing from a blank output, they also include the values of the steps `rho` and
`pub`. -/
def reshareOpened (s : Sid P A) : Option (List A × List A × List A) :=
  (x.openedAt s .coms).bind fun cs =>
    if s.fromBlank then (x.openedAt s .rho).bind fun rho => (x.openedAt s .pub).map fun pb => (cs, rho, pb)
    else some (cs, [], [])

/-- Rule S4: a member with a result that has all its own taken values of steps 3 and 4 builds the output on FIX. It signs
the sid, its position and the hash of the output, and sends this endorsement to all members. FIX is the held one (rule
R8). The gate starts no signing step after an earlier step gave no result. The specification also gives no result on a
revealed opening that is not binary. The act leaves out this test, which allows more runs. -/
def actEndorse (s : Sid P A) : Option (Res P A) :=
  (c.live x s).bind fun _ => (gateFix F x .noFixGate s).bind fun acks =>
    (if F .endorseEarly then some ((x.openedAt s .coms).getD [], (x.openedAt s .rho).getD [], (x.openedAt s .pub).getD [])
      else reshareOpened x s).bind fun y => signObj x s (.out (c.mkOut F s acks y.1 y.2.1 y.2.2))

/-- For each of the distinct positions `js`, the party at that position of some committee that the process approves signed
an endorsement on `o`. Only the flag `holdOutPooled` reads this test. -/
def pooledEndorsements (o : Out P A) (r : Committee P) (js : List ℕ) : Bool :=
  positionSet r.n js && js.all fun j => x.mem.any fun y => match y with
    | .ok (.committee r') => (r'.party j).any fun p => au p (.out o)
    | _ => false

/-- The output with the sid and fields of `o` but a t that is 1 lower. Only the flag `holdOutOtherHash` reads it. -/
def lowerKey (o : Out P A) : Out P A := ⟨o.sid, { o.body with key := o.body.key.map fun y => (y.1, y.2 - 1) }⟩

/-- Rule S7: a process holds an output only if the output names the ns of the process and has enough endorsements. The
endorsements are on its sid and hash, from f + 1 positions of one committee that the process approves, with the f of
that committee. The rule takes the committee that the output names as that of its session, and it limits what another
committee may sign. The act takes any approved committee, which allows more runs. The output and its endorsements may come from any source. The model has one ns.

The act reads no position and no session of the process, so it also models the client of rule W5. A client is a
process of an honest party that sits in no committee. The act leaves out the tests of the sid and of the task's
committees in rule W5, which allows more runs. -/
def actHoldOut (o : Out P A) (r : Committee P) (js : List ℕ) : Option (Res P A) :=
  if (F .holdOutUnapproved || x.has (.ok (.committee r))) &&
      (signedBy (if F .holdOutUnsigned then fun _ _ => true else au) r (if F .holdOutRepeats then js.dedup else js) 0
          (.out o) || (F .holdOutPooled && pooledEndorsements au x o r js) ||
        (F .holdOutOtherHash && signedBy au r js 0 (.out (lowerKey o)))) &&
      decide ((if F .holdOutShort then r.f else if F .holdOutSessionF then o.sid.f + 1 else r.f + 1) ≤ js.length) then
    some { facts := [.holds o] }
  else none

/-- One act of Give or box S. -/
def actOut : OutAct P A → Option (Res P A)
  | .give s j => c.actGive F x s j
  | .decode s js => c.actDecode F x s js
  | .ack s => c.actAck F x s
  | .endorse s => c.actEndorse F x s
  | .holdOut o r js => actHoldOut F au x o r js

end Ctx

end Gyre.Async
