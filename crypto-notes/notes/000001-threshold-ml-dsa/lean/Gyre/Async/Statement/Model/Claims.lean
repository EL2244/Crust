import Gyre.Async.Statement.Model.Knowledge
/-! # Claims on names, nonces, the plan, secrecy and keys

This module states the claims of the asynchronous protocol as properties of states. The memories, messages and
signatures in a state are those of honest processes, since `Ctx.step` starts no process of a corrupt party. No claim
has a premise on copies, on logs or on time, so each claim holds for any number of processes of a party and on any
logs.

`Asked` joins the five main claims:
1. No honest position is named: `NeverFails`.
2. No nonce meets two challenges: `OneChallenge`, with `OneDecision`, `OneOutcome`, `PointsTrue` and `AttemptsInTurn`.
3. No key signs past its plan: `PlanUse`, `OneSignature` and `OneSignedAttempt`, with `PointsTrue` and
`AttemptsInTurn`.
4. The adversary learns no key or shared value beyond what the parameters open: `DealingsHidden`, `PairsHidden`,
`KeyHidden`, `SharesCounted` and `SharesTotal`. `KeyHidden` names the values that the parameters open.
5. Only a key that the committee made reaches an output, and each held output comes with its key: `HeldShown`,
`OutputsTrue`, `ValuesTrue`, `OneKey` and `SeedsFixKey`.

The other claims support these five. -/

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- Tests whether a fact records points of step `st` of session `s`, in any run. -/
def Fact.usedIn (s : Sid P A) (st : Step) : Fact P A → Bool
  | .used s' st' .. => decide (s' = s ∧ st' = st)
  | _ => false

/-- Gives the step whose points or values a frame of boxes O, K, M and P carries. It gives `none` for every other frame. -/
def Pay.valuesOf : Pay P A → Option Step
  | .toKing st _ | .fromKing st .. | .shown st _ | .part st _ | .sums st _ | .check st _ | .mulVec st ..
  | .proof st _ | .ends st .. => some st
  | _ => none

namespace State

variable (σ : State P A)

/-- One process joins a session at one position, and all its joins of a session name one position and one share. Two
distinct processes never join a session at the same position. The claim does not count equal joins, and a second equal
join adds no fact that a later act reads. -/
def OneProcess : Prop :=
  ∀ (a b : ℕ) x y, σ.procs[a]? = some x → σ.procs[b]? = some y → ∀ s j sh j' sh', .joined s j sh ∈ x.mem →
    .joined s j' sh' ∈ y.mem → (j = j' ∨ a = b) → a = b ∧ j = j' ∧ sh = sh'

/-- The processes of one party echo one value for each decision of a session, kind and index. If two echoes of a party
have the same decision, they are equal. A copy of a party has another life, so it works under other session ids. -/
def OneEcho : Prop :=
  ∀ x ∈ σ.procs, ∀ y ∈ σ.procs, x.party = y.party → ∀ e e', .echoed e ∈ x.mem → .echoed e' ∈ y.mem →
    e.dec = e'.dec → e = e'

/-- Rule J4 lets a process join only if it approves the task. Rule E2 lets it echo a MSG only if it approves the message
under the output's key. So a process that made points of a step approved the session's task. If the step reads MSGs,
it also approved each message read, under a session key. The model never withdraws approvals. -/
def OwnApproval : Prop :=
  ∀ x ∈ σ.procs, ∀ s st run pub, .used s st run pub ∈ x.mem →
    .ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target) ∈ x.mem ∧
      (st.needs = some .msg → pub.msgs ≠ [] ∧ ∀ m ∈ pub.msgs, ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem)

/-- Honest holders hold one decision for each DEAL b, MSG j and FIX of a session. If two held decisions have one session, kind and index,
they are equal. This claim holds because two sets of T members share an honest member. -/
def OneDecision : Prop := ∀ e e', σ.Had (.held e) → σ.Had (.held e') → e.dec = e'.dec → e = e'

/-- All honest holders of a step's digest hold one digest (rule K4). By rule K5, a member sends its check once it holds
the digest. So each check of run 1 that an honest process made names a digest of that session and step, and the
process holds that digest. -/
def OneDigest : Prop :=
  (∀ dg dg', σ.Had (.digestHeld dg) → σ.Had (.digestHeld dg') → dg.sid = dg'.sid → dg.st = dg'.st → dg = dg') ∧
  ∀ x ∈ σ.procs, ∀ s st j pf, .proved s st 1 j pf ∈ x.mem →
    ∃ dg, pf.dg = some dg ∧ dg.sid = s ∧ dg.st = st ∧ .digestHeld dg ∈ x.mem

/-- All honest holders of a proof of prover j in a step and run hold the same proof. By rule P4, a member shows its points
of the ends only once it holds that proof. So the ends that an honest process records lie under a proof that the
process holds. -/
def OneProof : Prop :=
  (∀ s st run j pf pf', σ.Had (.proofHeld s st run j pf) → σ.Had (.proofHeld s st run j pf') → pf = pf') ∧
  ∀ x ∈ σ.procs, ∀ s st run j pf, .endsOn s st run j pf ∈ x.mem → .proofHeld s st run j pf ∈ x.mem

/-- Rule R5 has a process make each message once. So the processes of an honest party deal at most once per session and
dealing number b, with one list of keys and one header. -/
def OneDealing : Prop :=
  ∀ x ∈ σ.procs, ∀ y ∈ σ.procs, x.party = y.party → ∀ s keys H keys' H', .dealt s keys H ∈ x.mem →
    .dealt s keys' H' ∈ y.mem → H.b = H'.b → keys = keys' ∧ H = H'

/-- Rule R8: a process makes points of a step only in a session it joined. It must hold each DEAL they read. For a step
that reads MSGs, it must hold MSGs 1 to the index read, and for a step that reads FIX, it must hold FIX. Each value
read is one the process took. `UsedPrescribed` states which steps the values name. -/
def AfterHold : Prop :=
  ∀ x ∈ σ.procs, ∀ s st run pub, .used s st run pub ∈ x.mem → (∃ j sh, .joined s j sh ∈ x.mem) ∧ pub.deals ≠ [] ∧
    (∀ (b : ℕ) (D : Stmts P A), pub.deals[b]? = some D → .held (.deal s (b + 1) D) ∈ x.mem) ∧
    (st.needs = some .msg → pub.msgs ≠ [] ∧ ∀ (i m : ℕ), pub.msgs[i]? = some m → .held (.msg s (i + 1) m) ∈ x.mem) ∧
    (st.needs = some .fix → ∃ acks, pub.acks = some acks ∧ .held (.fix s acks) ∈ x.mem) ∧
    ∀ y ∈ pub.vals, .opened s y.1 y.2 ∈ x.mem

/-- No nonce meets two challenges, and each attempt reaches step 6 under one message (rules C1 and C2). All honest points
of steps 6, 7 and 8 of one attempt read the same DEALs. They also read the same MSG list. They take one value of each
taken step. Steps other than step 6 (`Step.w r`) read step 6's value, and all points of one step read the same list.
Step 6 computes w1 and c from these values, so an attempt has one message, one w1 and one challenge at all honest
members. Here `Step.attemptNo` gives the attempt of a step. `PlanUse` shows that an attempt's nonce serves no other
attempt. That the nonce serves no other session rests on `OneDealing` and on fresh keys, which the model takes as
given. -/
def OneChallenge : Prop :=
  ∀ s r st st' run run' pub pub', st.attemptNo = some r → st'.attemptNo = some r → σ.Had (.used s st run pub) →
    σ.Had (.used s st' run' pub') → pub.deals = pub'.deals ∧ pub.msgs = pub'.msgs ∧
      (∀ u xs xs', (u, xs) ∈ pub.vals → (u, xs') ∈ pub'.vals → xs = xs') ∧
      (st ≠ .w r → ∃ xs, (Step.w r, xs) ∈ pub.vals) ∧ (st = st' → pub = pub')

/-- Two openings of one step in one session carry the same values. Rule R13 says that a member derives an outcome only
from its own taken values, by the table in the specification. All honest processes take one value of each step, in
either run. With `OneDecision`, they therefore reach one outcome of each step, attempt and attempt set. -/
def OneOutcome : Prop := ∀ s st xs xs', σ.Had (.opened s st xs) → σ.Had (.opened s st xs') → xs = xs'

/-- The specification gives a held MSG at most one signature per session. Honest processes record at most one result for
each session and index j. `OneSignedAttempt` covers the values of step 8 that the adversary sees. -/
def OneSignature : Prop := ∀ s j sg sg', σ.Had (.result s j sg) → σ.Had (.result s j sg') → sg = sg'

/-- Rule S4: honest endorsements of outputs of one session name one output. -/
def OneOutput : Prop :=
  ∀ p p' o o', σ.SignedBy p (.out o) → σ.SignedBy p' (.out o') → o.sid = o'.sid → o = o'

def OpenedFrom (g : Sid P A) (st : Step) : Prop :=
  ∃ s o run pub acks, s.fromBlank = true ∧ s.out = some o ∧ o.sid = g ∧ σ.Had (.used s st run pub) ∧
    pub.acks = some acks ∧ σ.Had (.held (.fix s acks))

end State

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (σ : State P A)

/-- Each dealing that an echoed DEAL b counts is good on its counted header at more than f honest members of the session.
Its header names the shapes of the earlier DEALs as honest processes hold them, and rule D5's call 0 hashes these
DEALs. -/
def CountedGood : Prop :=
  ∀ s b sts, σ.Had (.echoed (.deal s b sts)) → ∀ d ∈ counted F s b sts,
    (∃ js, memberSet s js = true ∧ s.f < js.length ∧
      ∀ j ∈ js, ∃ x ∈ σ.procs, s.party j = some x.party ∧ ∃ key item, .good s d.1 d.2 key item ∈ x.mem) ∧
    ∃ Ds : List (Stmts P A), d.2.prev = c.shapes F s Ds ∧
      ∀ (b' : ℕ) (D : Stmts P A), Ds[b']? = some D → σ.Had (.held (.deal s (b' + 1) D))

/-- This claim gives true values for box D. Take a dealing that an echoed DEAL counts. Rule D5's claims hold on its true
values at 0. The points of it that an honest joined member holds are the true points at the member's position. Rule
D13 lets a member use only such points. The claim rests on `NoLuck`. -/
def OneFamily : Prop :=
  ∀ s b sts, σ.Had (.echoed (.deal s b sts)) → ∀ d ∈ counted F s b sts,
    c.Claims s d.1 d.2.prev (c.truePt s 0 d.1 d.2) ∧
    ∀ x ∈ σ.procs, ∀ j sh xs, .joined s j sh ∈ x.mem → .pts s d.1 d.2 xs ∈ x.mem →
      xs = (c.layout s d.2.prev).map (c.truePt s j d.1 d.2)

/-- Each frame of boxes O, K, M and P with values that an honest process sends is the prescribed one on true values, and
so is each give. Each goes to the prescribed party. Honest points never read two values of one decision or taken step.
The claim rests on `NoLuck`. -/
def PointsTrue : Prop := ∀ s, ¬ c.OffForm F σ s ∧ ¬ σ.TwoReads s

/-- Each value of a step that an honest process takes is the true one. The same holds for each share with openings that it
decodes from gives. The ends of prover j are the true polynomials read at j, under a proof that an honest process
holds. The claim rests on `NoLuck`. -/
def DecodedTrue : Prop :=
  (∀ s st xs, σ.Had (.opened s st xs) → ∃ pub, c.Prescribed F σ s st pub ∧
    xs = padded s.f (c.stepVals F s pub st (c.truePt s 0))) ∧
  (∀ x ∈ σ.procs, ∀ s v, .decoded s v ∈ x.mem → ∃ j pub, s.party' j = some x.party ∧
    c.Prescribed F σ s .give pub ∧ v = c.giveVals F s pub j (c.truePt s 0)) ∧
  ∀ s st run j e, σ.Had (.ends s st run j e) → ∃ pub pf,
    ((run = 1 ∧ c.PrescribedK F σ s st pub) ∨ (run = 2 ∧ c.PrescribedM F σ s st pub)) ∧
    σ.Had (.proofHeld s st run j pf) ∧ e = c.endsOn F s pub st run j pf (c.truePt s j)

/-- The values of a Multiply step that an honest process takes are x y − l for each product of the step's list, on the
true values of DEAL 1. It takes them by rule K7's check or from the kings of rule M4. Each vector that an honest king
takes by rule M3 is the true one. The claim rests on `NoLuck`. -/
def TakenTrue : Prop :=
  (∀ s st xs pub, σ.Had (.opened s st xs) → c.PrescribedK F σ s st pub → ∃ k, st = .pre k ∧
    xs = padded s.f ((c.circ.prods s (c.shapeOn F s pub) pub.vals k).map fun p =>
      let x := onFirst (c.wires F s pub (c.truePt s 0)); p.1.ev x * p.2.1.ev x - p.2.2.ev x)) ∧
  ∀ s st j k Ds pf xs, σ.Had (.took s st j k Ds pf xs) → ∃ pub, c.PrescribedM F σ s st pub ∧ pub.deals = Ds ∧
    xs = c.mulVals F s pub st j k (c.truePt s j)

/-- A step that reads a MSG runs only in a signing session. Its message must be one that members at T − f honest positions
approved under the output's key (rule E2). They must also have echoed it at the served index. So the message of a
forgery passed no hold. -/
def EchoedFirst : Prop :=
  ∀ s st run pub, σ.Had (.used s st run pub) → st.needs = some .msg → s.hd.kind = .sign ∧ ∃ m, pub.msg = some m ∧
    ∃ js, memberSet s js = true ∧ s.t - s.f ≤ js.length ∧ ∀ j ∈ js, c.honest s j = true ∧
      ∃ x ∈ σ.procs, s.party j = some x.party ∧ .echoed (.msg s pub.msgs.length m) ∈ x.mem ∧
        ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem

/-- No key signs past its plan (rules X3, R11, R5). Each step of an attempt is a first run of a signing session, below
`nattempts`, which is at most `maxAttempts`. The attempt's wires lie in DEAL 1's rows, and the step reads only these
and the key. Two attempts share no wire. One process makes the step's points, once. -/
def PlanUse : Prop :=
  (∀ s st run pub r, σ.Had (.used s st run pub) → st.attemptNo = some r → s.hd.kind = .sign ∧ run = 1 ∧
    r < c.circ.nattempts s (c.shapeOn F s pub) ∧ c.circ.nattempts s (c.shapeOn F s pub) ≤ c.circ.maxAttempts s ∧
    (∀ w ∈ c.circ.attemptWires s (c.shapeOn F s pub) r, c.InRows s [c.shapeOn F s pub] 1 w) ∧
    (∀ pt pt', (∀ k, c.wires F s pub pt (.key k) = c.wires F s pub pt' (.key k)) →
      (∀ w ∈ c.circ.attemptWires s (c.shapeOn F s pub) r, c.wires F s pub pt w = c.wires F s pub pt' w) →
      c.stepVals F s pub st pt = c.stepVals F s pub st pt') ∧
    ∀ st' run' pub' r', σ.Had (.used s st' run' pub') → st'.attemptNo = some r' → r ≠ r' →
      ∀ w ∈ c.circ.attemptWires s (c.shapeOn F s pub) r, w ∉ c.circ.attemptWires s (c.shapeOn F s pub') r') ∧
  ∀ (a b : ℕ) x y, σ.procs[a]? = some x → σ.procs[b]? = some y → x.party = y.party → ∀ s st, st.attemptNo ≠ none →
    x.mem.countP (Fact.usedIn s st) ≤ 1 ∧ (x.mem.any (Fact.usedIn s st) → y.mem.any (Fact.usedIn s st) → a = b)

/-- Rule R13: the signature that attempt r gives on true values if its step 8 reads `pub`. It is the circuit's result on
the message of the last index that `pub` names, on step 8's true values at 0, and on the values that `pub` names. It
is `none` if the attempt gives no signature. -/
def trueSignature (s : Sid P A) (pub : Pub P A) (r : ℕ) : Option A :=
  pub.msg.bind fun m => c.circ.result s (c.shapeOn F s pub) m
    (valsOn (valsAt ((.lam r, padded s.f (c.stepVals F s pub (.lam r) (c.truePt s 0))) :: pub.vals))
      (.lam r :: c.circ.reads s (c.shapeOn F s pub) (.lam r))) r

/-- This claim reads what the adversary sees. Take two attempts whose step 8 honest members started on one served index,
and whose true values each give a signature. They are one attempt with one signature. A later attempt set may serve
the same index if the earlier one gave none (rule C1). The claim rests on `NoLuck`. -/
def OneSignedAttempt : Prop :=
  ∀ s r r' run run' pub pub' sg sg', σ.Had (.used s (.lam r) run pub) → σ.Had (.used s (.lam r') run' pub') →
    pub.msgs.length = pub'.msgs.length → c.trueSignature F s pub r = some sg → c.trueSignature F s pub' r' = some sg' →
    r = r' ∧ sg = sg'

section Waves

variable (s : Sid P A) (η : Shape) (V : Step → List A) (vals : List (Step × List A))

/-- Box C: attempt r is live if it lies below the session's `nattempts` and the circuit leaves it live on the values of
the pre steps. The pre steps are steps 1 to 5 of all attempts. -/
def liveAttempt (r : ℕ) : Bool :=
  decide (r < c.circ.nattempts s η) && c.circ.live s η (valsOn V ((List.range (c.circ.npre s η)).map .pre)) r

/-- Box C splits the live attempts, in order, into attempt sets of `w` attempts each, where `w` is `c.circ.attemptSet`.
This function gives the number, counted from 0, of the attempt set of a live attempt `r`: the count of live attempts
below `r`, divided by `w`. -/
def attemptSetNumber (r : ℕ) : ℕ := (List.range r).countP (c.liveAttempt s η V) / c.circ.attemptSet

/-- Step 6 voids attempt `r`. The test reads the values of the steps that step 7 reads, step 6 among them. -/
def voidAttempt (r : ℕ) : Bool := c.circ.voids s η (valsOn V (c.circ.reads s η (.psi r))) r

/-- Step 7 accepts attempt `r` if its values lie in their ranges. The test reads the values of the steps that step 8
reads, steps 6 and 7 among them. An attempt that step 6 voids has no step 7, so it is not accepted. -/
def acceptedAttempt (r : ℕ) : Bool :=
  !c.voidAttempt s η V r && c.circ.accepts s η (valsOn V (c.circ.reads s η (.lam r))) r

/-- Rule C3: attempt `r` is the first accepted attempt of its attempt set, in order. Step 7 accepts it, and it accepts no
live attempt below `r` in the same attempt set. -/
def firstAccepted (r : ℕ) : Bool :=
  c.acceptedAttempt s η V r && (List.range r).all fun r' =>
    !(c.liveAttempt s η V r' && decide (c.attemptSetNumber s η V r' = c.attemptSetNumber s η V r) && c.acceptedAttempt s η V r')

/-- Rule C1: attempt set `k` gave a signature on the message `m`. The first accepted attempt of attempt set `k` gives one
if the circuit's result on its step 8, and on the steps that step 8 reads, is defined (rule R13). -/
def attemptSetSigned (m k : ℕ) : Bool :=
  (List.range (c.circ.nattempts s η)).any fun r =>
    c.liveAttempt s η V r && decide (c.attemptSetNumber s η V r = k) && c.firstAccepted s η V r &&
      (c.circ.result s η m (valsOn V (.lam r :: c.circ.reads s η (.lam r))) r).isSome

/-- Rule C1: an attempt set serves MSG `j` if exactly `j - 1` earlier attempt sets gave a signature, by the member's own
values, on the MSGs that they served. Here attempt set `k` serves the index `j`. The function `index` gives each
attempt set up to `k` the index that it serves. The list `ms` holds the messages of the indices 1, 2 and on. -/
def Serves (ms : List ℕ) (k j : ℕ) : Prop :=
  ∃ index : ℕ → ℕ, index k = j ∧ ∀ a ≤ k,
    index a = 1 + (List.range a).countP fun b => (msgAt ms (index b)).any fun m => c.attemptSetSigned s η V m b

/-- The list `vals` holds the values that decide whether attempt `r` is void, rejected or accepted. These are the values
that `voidAttempt` reads and, unless the attempt is void, the values that `acceptedAttempt` reads. -/
def Tested (r : ℕ) : Prop :=
  (∀ u ∈ c.circ.reads s η (.psi r), u ∈ vals.map (·.1)) ∧
    (c.voidAttempt s η (valsAt vals) r = false → ∀ u ∈ c.circ.reads s η (.lam r), u ∈ vals.map (·.1))

/-- Rule C3: attempt set `k` is settled on `vals`. The list tests each live attempt of the set. Either step 7 accepts none
of them, or `vals` holds the step 8 values of the first accepted one, whatever they give. The definition also asks for
the tests of later attempts, since rule C3 runs steps 6 and 7 for the whole attempt set together. -/
def Settled (k : ℕ) : Prop :=
  (∀ r, c.liveAttempt s η (valsAt vals) r = true → c.attemptSetNumber s η (valsAt vals) r = k → c.Tested s η vals r) ∧
    ((∀ r, c.liveAttempt s η (valsAt vals) r = true → c.attemptSetNumber s η (valsAt vals) r = k →
        c.acceptedAttempt s η (valsAt vals) r = false) ∨
      ∃ r, c.liveAttempt s η (valsAt vals) r = true ∧ c.attemptSetNumber s η (valsAt vals) r = k ∧
        c.firstAccepted s η (valsAt vals) r = true ∧ Step.lam r ∈ vals.map (·.1))

/-- Rules C1 to C3 for step `st` of attempt `r`, which reads `vals` and serves index `j` of the messages `ms`. The list
`vals` holds steps 1 to 5, and the attempt is live on them. Its attempt set serves `j`, and each earlier set is
settled. Step 7 needs an attempt that is not void. Step 8 needs the first accepted attempt, with each live attempt of
its set up to it tested. -/
def InTurn (ms : List ℕ) (j : ℕ) (st : Step) (r : ℕ) : Prop :=
  (∀ k < c.circ.npre s η, Step.pre k ∈ vals.map (·.1)) ∧ c.liveAttempt s η (valsAt vals) r = true ∧
    c.Serves s η (valsAt vals) ms (c.attemptSetNumber s η (valsAt vals) r) j ∧
    (∀ k < c.attemptSetNumber s η (valsAt vals) r, c.Settled s η vals k) ∧
    (st = .psi r → c.voidAttempt s η (valsAt vals) r = false) ∧
    (st = .lam r → c.firstAccepted s η (valsAt vals) r = true ∧ ∀ r' ≤ r, c.liveAttempt s η (valsAt vals) r' = true →
      c.attemptSetNumber s η (valsAt vals) r' = c.attemptSetNumber s η (valsAt vals) r → c.Tested s η vals r')

end Waves

def ReadsNamed : Prop :=
  ∀ s η m vals vals' st r, st.attemptNo = some r → r < c.circ.nattempts s η →
    (∀ u ∈ c.circ.reads s η st, valsAt vals u = valsAt vals' u) →
    c.circ.forms s η m vals st = c.circ.forms s η m vals' st

/-- The values `xs` are the true values of step `st` of a signing session, under DEAL 1 with statements `D` and messages
`ms`. They are the step's values at 0, zero-padded, on a list `vals` of true values. A step outside the attempts reads
exactly what the circuit names and no message. An attempt's step meets `InTurn` and reads the first `j` messages. -/
inductive TrueInTurn (s : Sid P A) (D : Stmts P A) (ms : List ℕ) : Step → List A → Prop where
  | mk {st vals j xs} : (∀ u ∈ c.circ.reads s (c.shape F s 1 D) st, u ∈ vals.map (·.1)) → j ≤ ms.length →
      (st.attemptNo = none → j = 0 ∧ vals.map (·.1) = c.circ.reads s (c.shape F s 1 D) st) →
      (∀ r, st.attemptNo = some r → c.InTurn s (c.shape F s 1 D) vals ms j st r) →
      (∀ y ∈ vals, TrueInTurn s D ms y.1 y.2) →
      xs = padded s.f (c.stepVals F s ⟨[D], ms.take j, none, vals⟩ st (c.truePt s 0)) → TrueInTurn s D ms st xs

/-- The frame carries what its step gives on `pub`. Rule O2: a `shown` frame carries the sender's true points. Rule O1: a
`toKing` frame carries their columns for the king at the receiver's position. A `fromKing` frame carries the columns
of the true values at the king's position. No other payload meets the definition. `PointsTrue` checks the opening
method and the receiver. -/
def FrameOn (fr : Frame P A) (pub : Pub P A) : Prop :=
  match fr.pay with
  | .shown st xs => xs = c.stepVals F fr.sid pub st (c.truePt fr.sid fr.src)
  | .toKing st xs => xs = kingVec fr.sid.f (c.stepVals F fr.sid pub st (c.truePt fr.sid fr.src)) fr.dst
  | .fromKing st _ xs => xs = kingVec fr.sid.f (c.stepVals F fr.sid pub st (c.truePt fr.sid 0)) fr.src
  | _ => False

/-- Rules C1 to C3. Each started step of an attempt read DEAL 1 alone and all values that the circuit names for it. These
values are true (`TrueInTurn`), and the step meets `InTurn` at the index of its last message. Each network frame that
carries values of such a step comes from a process of its sender that started the step. The frame meets `FrameOn` on
that start. -/
def AttemptsInTurn : Prop :=
  (∀ s st run pub r, σ.Had (.used s st run pub) → st.attemptNo = some r → pub.deals = [pub.deal] ∧
    (∀ u ∈ c.circ.reads s (c.shape F s 1 pub.deal) st, u ∈ pub.vals.map (·.1)) ∧
    (∀ y ∈ pub.vals, c.TrueInTurn F s pub.deal pub.msgs y.1 y.2) ∧
    c.InTurn s (c.shape F s 1 pub.deal) pub.vals pub.msgs pub.msgs.length st r) ∧
  ∀ y ∈ σ.net, ∀ fr st, y.x.2 = .frame fr → fr.pay.valuesOf = some st → st.attemptNo ≠ none →
    ∃ x ∈ σ.procs, x.party = y.p ∧ ∃ pub, .used fr.sid st 1 pub ∈ x.mem ∧ c.FrameOn F fr pub

/-- The values `ys` are those of the blank output that the key generation `g` makes, chunk by chunk. These values are s1,
s2 and 12 values ω, laid out in three chunks and padded with zeros. The circuit forms them on the true values of DEAL
1. Past `g.chunks'`, every entry of `ys` is zero. -/
def ValuesAre (g : Sid P A) (ys : ℕ → A) : Prop :=
  ∃ pub, c.Prescribed F σ g .give pub ∧ ∀ k, ys k = if k < g.chunks' then
    c.newVal g (c.shapeOn F g pub) pub.vals (c.wires F g pub (c.truePt g 0)) k else 0

/-- Every opening of a new share is a vector of bits. The specification draws each opening as 3,584 bits. The claim covers
any wires and any values that the steps before Give open on them, if the values meet the preconditions and the circuit
runs on them. For each position in `s.positions'`, every opening of that position's new share is then binary. This is
a property of the circuit. It stays outside `Good`, since only the claims on outputs read it, and `Wit.bitsOk` proves
it for the witness's circuit. -/
def BitsOk : Prop :=
  ∀ s η (x : Wire → A) vals, vals.map (·.1) = c.circ.reads s η .give → (∀ y ∈ vals, c.PreOn s η x y.1 y.2) →
    c.circ.runs s η vals .give = true → ∀ j ∈ s.positions', binaryOpenings (c.newShare s η vals x j) = true

/-- The shares `sh` are the true shares of the output `o` on the values `ys`. For each chunk k, the entries of the shares
lie on a polynomial of degree `o.body.committee.d`. That polynomial takes the value `ys k` at 0. Position j's share is
the value of this polynomial at j, and each chunk of a share has a commitment with an opening of its own. Each
position in `o.sid.positions'` passes the test of rule S8 with its share: its openings are binary and give that
position's commitments. -/
def TrueShares (o : Out P A) (ys : ℕ → A) (sh : ℕ → Share A) : Prop :=
  (∀ k < o.body.chunks, IsPoly K o.body.committee.d (fun j => ((sh j).getD k 0).1) ∧ ((sh 0).getD k 0).1 = ys k) ∧
    ∀ j ∈ o.sid.positions', c.sharePass F o j (sh j) = true

/-- Each output that an honest process holds, possibly a client (rule W5), lies in a joined session whose target is its
committee. The output has a key exactly if the session's `src` is nonempty, and it keeps the session's key if there is
one. An honest process of that session signed the output. It built the output by rule S4 from its held FIX and opened
values. -/
def HeldShown : Prop :=
  ∀ o, σ.Had (.holds o) → σ.Joined o.sid ∧ o.body.committee = o.sid.hd.target ∧
    (o.body.key.isSome = true ↔ o.sid.src ≠ []) ∧ (∀ y ∈ o.sid.key, o.body.key = some y) ∧
    ∃ x ∈ σ.procs, c.cor x.party = false ∧ σ.SignedBy x.party (.out o) ∧ (∃ j sh, .joined o.sid j sh ∈ x.mem) ∧
      ∃ acks cs rho pb, .held (.fix o.sid acks) ∈ x.mem ∧ .opened o.sid .coms cs ∈ x.mem ∧
        (o.sid.fromBlank = true → .opened o.sid .rho rho ∈ x.mem ∧ .opened o.sid .pub pb ∈ x.mem) ∧
        o = c.mkOut Faults.none o.sid acks cs rho pb

/-- Only a key that the committee made reaches an output. The claim assumes `BitsOk` and speaks of each output that any
honest process holds, including a client under rule W5. Each such output descends from a key generation that an honest
process joined (rule S7). The blank output of that key generation has the true values `ys`, and the claim states three
properties of the held output.
- If the output has no source, it is the blank output of the key generation, and it has no key.
- Every other output holds the key that the circuit reads from ω and from t = A s1 + s2 on `ys` (`keyOn`). A resharing
from the blank output opens that key, and each later resharing keeps it.
- Its shares are the true shares on `ys`, so they all pass through the same s1, and each honest position reads its own
share (rule S8).

The claim rests on `NoLuck`. `HeldShown` says who built the output. -/
def OutputsTrue : Prop :=
  c.BitsOk → ∀ o, σ.Had (.holds o) → o.sid.origin.hd.kind = .keygen ∧ σ.Joined o.sid.origin ∧
    ∃ ys, c.ValuesAre F σ o.sid.origin ys ∧
      o.body.key = (if o.sid.src = [] then none else some (c.keyOn o.sid.origin.f' ys)) ∧
      ∃ sh, c.TrueShares F o ys sh ∧
        ∀ j p, o.body.committee.party j = some p → c.cor p = false → c.readShare p o j = some (sh j)

/-- Rule X2: an output's values are Lagrange sums at 0 of the shares of the first d + 1 counted dealers. This claim
assumes `BitsOk`. In each joined session that is not a key generation, the key wires at point 0 of each prescribed
step equal the values `ys` of the session's origin, chunk by chunk. So signing uses the s1 that key generation made. -/
def ValuesTrue : Prop :=
  c.BitsOk → ∀ s st pub, σ.Joined s → s.src ≠ [] → c.Prescribed F σ s st pub →
    ∃ ys, c.ValuesAre F σ s.origin ys ∧ ∀ k < s.chunks, c.wires F s pub (c.truePt s 0) (.key k) = ys k

/-- All resharings from blank outputs of one key generation open one ω and one t. The claim assumes `BitsOk`. In such
resharings, honest processes take equal values of the step `rho` and equal values of the step `pub`. All outputs that
hold a key, that honest processes hold and whose chains start at one key generation hold one key. Outputs that descend
from one blank output start at one key generation, so the claim covers them. The holders may be clients (rule W5). The
claim does not assume that each honest party approves resharings from at most one blank output, so two key generations
may give two keys. It rests on `NoLuck`. -/
def OneKey : Prop :=
  c.BitsOk →
    (∀ s s' st xs xs', s.fromBlank = true → s'.fromBlank = true → s.origin = s'.origin → st = .rho ∨ st = .pub →
      σ.Had (.opened s st xs) → σ.Had (.opened s' st xs') → xs = xs') ∧
    ∀ o o' y y', σ.Had (.holds o) → σ.Had (.holds o') → o.sid.origin = o'.sid.origin →
      o.body.key = some y → o'.body.key = some y' → y = y'

/-- Rule K, under `BitsOk`: each output that an honest process holds has `d < n - f` and at least `n - f` honest members.
Its origin is a key generation with values `ys`, which fix the output's key, or none if blank. Each honest position
reads a share passing rule S8 from the output and its storage seed. Any more than d of these shares interpolate at 0
to `ys`. -/
def SeedsFixKey : Prop :=
  c.BitsOk → ∀ o, σ.Had (.holds o) → o.body.committee.d < o.body.committee.n - o.body.committee.f ∧
    o.body.committee.n - o.body.committee.f ≤ (o.body.committee.ps.filter fun p => !c.cor p).length ∧
    o.sid.origin.hd.kind = .keygen ∧ ∃ ys, c.ValuesAre F σ o.sid.origin ys ∧
      o.body.key = (if o.sid.src = [] then none else some (c.keyOn o.sid.origin.f' ys)) ∧
      ∃ sh : ℕ → Share A,
        (∀ j p, o.body.committee.party j = some p → c.cor p = false →
          c.readShare p o j = some (sh j) ∧ c.sharePass F o j (sh j) = true) ∧
        ∀ js, positionSet o.body.committee.n js = true → o.body.committee.d < js.length →
          (∀ j ∈ js, ∃ p, o.body.committee.party j = some p ∧ c.cor p = false) →
          ∀ k < o.body.chunks, c.I.interp js (fun j => ((sh j).getD k 0).1) 0 = ys k

/-- Box D: take a session whose committee meets `committeeOk`. In no dealing does the adversary know an honest dealer's
key toward an honest position, or that position's points. The atom `pt` stands for all of a position's points of a
dealing. Complaints, helps and relays leave only on a corrupt dealer. -/
def DealingsHidden : Prop :=
  ∀ s b i l, c.committeeOk s.committee = true → c.honest s i = true → c.honest s l = true →
    ¬ c.Knows F σ (.pt s b i l) ∧ ¬ c.Knows F σ (.key s b i l)

/-- In each session that an honest process joined, the adversary knows no honest position's points of the uniform values
or the output values. This covers its points of ν, zeros and masks. The adversary also knows no pad between two honest
positions. So it knows neither these values as a whole nor the attempts' nonces. It learns only what the prescribed
frames show. -/
def PairsHidden : Prop :=
  ∀ s, σ.Joined s →
    (∀ l, c.honest s l = true → ¬ c.Knows F σ (.spt s l) ∧ (∀ st, ¬ c.Knows F σ (.zero s st l)) ∧
      ∀ st i, c.honest s i = true → ¬ c.Knows F σ (.pad s st i l)) ∧
    ¬ c.Knows F σ (.pairs s) ∧ ¬ c.Knows F σ (.nonce s)

/-- This claim covers the new shares of a resharing or key generation that an honest process joined. The adversary knows a
chunk of an honest position's share only if a held FIX leaves that position unacknowledged (rule S3). At most `a'`
positions are unacknowledged. The claim does not cover a circuit that gives two positions one opening, which `Good`
allows. -/
def SharesCounted : Prop :=
  ∀ s j, σ.Joined s → s.hd.kind ≠ .sign → c.honest' s j = true → c.Knows F σ (.share s j) →
    ∃ acks, σ.Had (.held (.fix s acks)) ∧ j ∈ unacked s acks ∧ (unacked s acks).length ≤ s.a'

def SharesTotal : Prop :=
  ∀ s js, σ.Joined s → s.hd.kind ≠ .sign → positionSet s.n' js = true → (∀ j ∈ js, c.Knows F σ (.share s j)) →
    js.length ≤ s.d'

def KeyHidden : Prop :=
  ∀ g, g.hd.kind = .keygen → σ.Joined g → ¬ c.Knows F σ (.val g .s1) ∧ ¬ c.Knows F σ (.val g .s2) ∧
    (c.Knows F σ (.val g .omega) → σ.OpenedFrom g .rho) ∧ (c.Knows F σ (.val g .tee) → σ.OpenedFrom g .pub)

/-- No honest position is named. This is property (N) at members: under `Few` and `Exact`, no rebuild or complaint
convicts an honest dealer. The property excludes collisions, forged identity signatures and equal lives. Each recorded
failure names a corrupt party at its position. No complaint (rule D14), help (rule D15) or relay (rule D16) leaves on
an honest dealer. So false parts, sums and vectors never lead to an honest dealer being named. Statements that do not
say good, asks and the marks of rule D3 also list positions. They show a delay and not a cheat, and the specification
does not count them as evidence. -/
def NeverFails : Prop :=
  (∀ s b i q, σ.Had (.failed s b i q) → c.cor q = true ∧ s.party i = some q) ∧
  ∀ s l i b, ((∃ lvs, σ.Had (.made s l (.complaint i b lvs))) ∨
    (∃ k lf, σ.Had (.made s l (.help i b k lf))) ∨ ∃ xs, σ.Had (.made s l (.relay i b xs))) → c.honest s i = false

/-- Property (N) at an outside reader: the reader's tests never convict an honest dealer. The reader approves the
session's committee (`committeeOk`), which meets `Few`. It has a valid OPEN and a DEAL `b` whose statements carry
their signers' signatures. It runs a member's tests of rule D14 on the header that this DEAL counts. The header names
the DEALs before it, as its hash does in the specification (rule D6). On an honest dealer, f + 1 valid stubs of
distinct positions with a rooted total agree at `l`, so no complaint convicts. -/
def NeverNamed : Prop :=
  ∀ s b sts i H l lvs, c.committeeOk s.committee = true → openOk F s = true →
    (∀ z ∈ sts, stmtOk F (c.auth σ) s b z.1 z.2 = true) → countedAt F s b sts i = some H → c.honest s i = true → c.stubsOk F s i H l lvs = true →
    c.agreeOn s i H l lvs = true

/-- A claim holds in every state that the game reaches without faults, for every circuit that meets `Good`. -/
def Always (Q : State P A → Prop) : Prop := c.Good → ∀ σ, c.Reachable Faults.none σ → Q σ

/-- If the context is good (`c.Good`), the claim `Q` holds in each state that is reachable with no faults and in which no
test passed by luck (`NoLuck`). -/
def AlwaysNoLuck (Q : State P A → Prop) : Prop :=
  c.Good → ∀ σ, c.Reachable Faults.none σ → c.NoLuck σ → Q σ

def Fails (Q : State P A → Prop) : Prop := c.Good ∧ ∃ σ, c.Reachable F σ ∧ c.NoLuck σ ∧ ¬ Q σ

/-- Every session that an honest process joined has a committee that passes `committeeOk`, and so has at most f corrupt
positions (rules J3, J4, J5). A resharing or key generation also has such a target. Its OPEN passes `openOk` (rule
J2). Some honest process, not necessarily the joiner, holds each output, and a signing session has a key. -/
def JoinedOk : Prop :=
  ∀ s, σ.Joined s → c.committeeOk s.committee = true ∧ (s.hd.kind ≠ .sign → c.committeeOk s.hd.target = true) ∧
    openOk Faults.none s = true ∧ (∀ o ∈ s.out, σ.Had (.holds o)) ∧ (s.hd.kind = .sign → s.key.isSome = true)

def TheoremPlain : Prop :=
  c.Always fun σ => σ.OneProcess ∧ σ.OneEcho ∧ σ.OwnApproval ∧ σ.OneDecision ∧ σ.OneDigest ∧ σ.OneProof ∧
    σ.OneDealing ∧ σ.AfterHold ∧ c.CountedGood Faults.none σ ∧ c.EchoedFirst σ ∧ c.PlanUse Faults.none σ ∧ c.HeldShown σ ∧
    c.DealingsHidden Faults.none σ ∧ c.NeverFails σ ∧ c.JoinedOk σ

def TheoremNoLuck : Prop :=
  c.AlwaysNoLuck fun σ => c.OneFamily Faults.none σ ∧ c.PointsTrue Faults.none σ ∧ c.DecodedTrue Faults.none σ ∧
    c.TakenTrue Faults.none σ ∧ σ.OneChallenge ∧ c.AttemptsInTurn Faults.none σ ∧ σ.OneOutcome ∧ σ.OneSignature ∧
    c.OneSignedAttempt Faults.none σ ∧ σ.OneOutput ∧ c.OutputsTrue Faults.none σ ∧ c.ValuesTrue Faults.none σ ∧ c.OneKey σ ∧
    c.SeedsFixKey Faults.none σ ∧ c.PairsHidden Faults.none σ ∧ c.SharesCounted Faults.none σ ∧
    c.SharesTotal Faults.none σ ∧ c.KeyHidden Faults.none σ

def Asked : Prop :=
  (c.Always fun σ => c.NeverFails σ ∧ σ.OneDecision ∧ σ.OneDealing ∧ c.EchoedFirst σ ∧ c.PlanUse Faults.none σ ∧
    c.DealingsHidden Faults.none σ ∧ c.HeldShown σ ∧ σ.AfterHold ∧ c.JoinedOk σ) ∧
  c.AlwaysNoLuck fun σ => c.OneFamily Faults.none σ ∧ σ.OneChallenge ∧ c.AttemptsInTurn Faults.none σ ∧ σ.OneOutcome ∧
    c.PointsTrue Faults.none σ ∧ σ.OneSignature ∧ c.OneSignedAttempt Faults.none σ ∧ c.PairsHidden Faults.none σ ∧
    c.KeyHidden Faults.none σ ∧ c.SharesCounted Faults.none σ ∧ c.SharesTotal Faults.none σ ∧
    c.OutputsTrue Faults.none σ ∧ c.ValuesTrue Faults.none σ ∧ c.OneKey σ ∧ c.SeedsFixKey Faults.none σ

end Ctx

end Gyre.Async
