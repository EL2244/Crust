import Gyre.Async.Statement.Model.Dealing
import Gyre.Async.Statement.Model.Outputs
/-! # The ideal log: rules J3, D12, S2, S5 and R16

This module defines logs, the test that decides which entries of a log are valid, and the flags that switch off single
parts of that test.

A log is a list of valid entries, oldest first. The model treats a skipped entry as no step of the game. In the
specification, a log gives each process its entries, and for secrecy the adversary chooses them. The model therefore
accepts each OPEN of the form of rule J2 that passes rule J3, each close and each message. Its safety claims hold
under any rule of boxes L, B and W that picks among these entries. The argument `auth` says whether a party's
signature on an object passes. -/

namespace Gyre.Async

namespace Flag
/-- Rule D12 makes a DEAL valid only if threshold T or more dealings count. With this flag on, the test accepts f + 1
counted dealings. -/
def dealShort : Flag := ⟨11⟩
/-- Rule D12 lets DEAL b hold at most one statement per member. With this flag on, the test no longer checks that the
positions of the statements are distinct members. -/
def dealRepeats : Flag := ⟨2320⟩
/-- Rules R1 and R6 let an entry or object that carries others pass only if each of them passes. With this flag on, the
test no longer checks the signatures on the statements of a DEAL. -/
def dealUnsigned : Flag := ⟨2322⟩
/-- Rule J2 makes an OPEN name an output's hash. With this flag on, the test accepts an OPEN of signing or resharing that
names no output. -/
def openNoOutput : Flag := ⟨2324⟩
/-- Rule J2 makes an OPEN name an output's hash, except in key generation, which has no output. With this flag on, the
test accepts an OPEN of key generation that names an output, and the session then reads it as its output. -/
def keygenWithOutput : Flag := ⟨3971⟩
/-- Rule J3 makes an OPEN valid only if `m ≤ t + a`. With this flag on, the test drops this bound. -/
def openMany : Flag := ⟨3500⟩
/-- Rule J3 makes an OPEN valid only if `t ≤ m`. With this flag on, the test drops this bound. -/
def openFew : Flag := ⟨3501⟩
/-- The specification requires that in DEAL b, b is 1, or b is 2 or 3 and the log already holds DEAL b − 1. With this flag
on, the test accepts any b. -/
def dealAnyNumber : Flag := ⟨3502⟩
/-- This flag switches off three rules at once. Rule R5 says that a process takes the first valid entry of each kind, sid
and index, and never replaces what it signed, echoed or took. Rule R7 says that a member echoes once. Rule R16 says
that an entry counts only while its session has no entry of its kind and index.

With this flag on, a later decision of the same kind and index can enter the log (against rule R16). A member can also
echo the newest such decision (against rule R5) and can echo again (against rule R7).

The argument for using one flag is informal. Undoing one or two of these rules alone gives no failing run. Every act
reads a log through `Log.decision`, which returns the first entry of its kind and index, so a second entry is read
only if rule R5 is undone. A member that echoes the newest entry still echoes once unless rule R7 is undone. -/
def echoAgain : Flag := ⟨3803⟩
/-- Rule R6 lets a statement count only for the sid, dealing, dealer, header and digest that it names. With this flag on,
the test no longer checks the sid. -/
def stmtAnySid : Flag := ⟨3808⟩
/-- Rule S5 requires a certificate entry to hold endorsements on its output's hash from f + 1 positions of the session's
committee. The rule also makes such an entry valid only in resharing and key generation. With this flag on, the test
drops both checks. -/
def certUntested : Flag := ⟨3891⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- A log is a list of entries, oldest first. -/
abbrev Log (P A : Type) := List (Entry P A)

namespace Log

variable (lg : Log P A)

/-- The log holds a certificate entry for an output whose sid is `s`. -/
def certified (s : Sid P A) : Bool :=
  lg.any fun e => match e with
    | .cert o _ => decide (o.sid = s)
    | _ => false

/-- Rule R16: session `s` is open. The log holds the OPEN of `s`, and it holds neither a close of `s` nor a certificate
entry for an output of `s`. In the specification, only the session's close on its log, a certificate entry that this
log gives, or rule L6 erases a session. -/
def isOpen (s : Sid P A) : Bool := decide (.opn s ∈ lg) && !decide (.cls s ∈ lg) && !lg.certified s

/-- This returns the first entry of the log whose kind and index are `k` for session `s`, if there is one. -/
def decision (s : Sid P A) (k : Dec) : Option (Entry P A) := lg.find? fun e => decide (e.dec = some (s, k))

end Log

namespace Ctx

variable (c : Ctx K A P)

/-- Rules R6 and R9: the parties at the positions `js` of committee `r` signed `b`, and `js` lists `m` or more distinct
positions of `r`. A position passes if some party at it has a signature on `b` that passes under `auth`. By rule R6, a
signer's position need not be a member. -/
def signedBy (auth : P → Signed P A → Bool) (r : Committee P) (js : List ℕ) (m : ℕ) (b : Signed P A) : Bool :=
  positionSet r.n js && decide (m ≤ js.length) && js.all fun j => (r.party j).any fun p => auth p b

/-- Rule R6: the statement `st` of position `h` passes this test if all of the following hold:
- it names session `s`;
- it names dealing `b`;
- it names its own position `h` and the life that `s` lists for `h`;
- its signature passes under the key of a party at that position.

The flag `stmtAnySid` drops the test of the sid, and the flag `stmtAnyDealing` drops the test of the dealing.

The test leaves out the bound of 4N on the count from rule D8 (see rule R3). An honest signer keeps to this bound, and
no rule reads a statement's count in a DEAL, so leaving it out only allows more runs. -/
def stmtOk (F : Faults) (auth : P → Signed P A → Bool) (s : Sid P A) (b h : ℕ) (st : Stmt P A) : Bool :=
  decide ((if F .stmtAnySid then s else st.sid) = s ∧ st.position = h ∧ s.life h = some st.life) &&
    (F .stmtAnyDealing || decide (st.b = b)) &&
    (s.party h).any fun p => auth p (.stmt st)

/-- Rules J2 and J3: the form of an OPEN. It names an output's hash, except in key generation, and a target committee,
except in signing. The OPEN is also valid only if its list of lives has one entry per position, `t ≤ m` and `m ≤ t +
a`. The flags `keygenWithOutput`, `openNoOutput`, `openFew` and `openMany` each switch off one of these tests. -/
def openOk (F : Faults) (s : Sid P A) : Bool :=
  (F .keygenWithOutput || decide (s.hd.kind = .keygen → s.src = [])) &&
    (F .openNoOutput || decide (s.src = [] → s.hd.kind = .keygen)) &&
    decide (s.hd.kind = .sign → s.hd.target = .empty) &&
    decide (s.hd.lives.length = s.n) && (F .openFew || decide (s.t ≤ s.m)) && (F .openMany || decide (s.m ≤ s.t + s.a))

/-- This is the test that a process makes on an entry of sequencer `w`'s log `lg`, following the specification.

Rule R16 lets an entry count only by its log's own rule and for that log's sequencer. The entry counts only while its
session is open and has no entry of its kind and index, except under rule S7. An open session has its OPEN on this
log, and the OPEN names the sequencer. The model accepts each close of a session of this sequencer.

By rule R6, a signed object that names another sid, dealing or output than its entry fails, and by rule R1 so does
that entry.

The test for each kind of entry is as follows:
- DEAL b: b is 1, or b is 2 or 3 and the log already holds DEAL b − 1. Its statements come from distinct members and
pass `stmtOk`, and threshold T or more dealings count.
- MSG: it belongs to a signing session, and its index j satisfies `1 ≤ j ≤ c.maxAttemptSets s`. The specification has
a member skip j above the plan's attempt sets. The model skips such a MSG at every process, since only a member's echo
and hold read a MSG.
- FIX: it passes `fixOk`.
- Certificate entry: by rule S5, it holds an output that names its sid, so the output gives the entry's session. The
session is not a signing session, and the entry holds endorsements from f + 1 positions of the session's committee. -/
def valid (F : Faults) (auth : P → Signed P A → Bool) (w : ℕ) (lg : Log P A) : Entry P A → Bool
  | .opn s => decide (s.hd.sequencer = w) && openOk F s
  | .cls s => decide (s.hd.sequencer = w)
  | .deal s b sts => lg.isOpen s && (F .echoAgain || (lg.decision s (.deal b)).isNone) &&
      (F .dealAnyNumber || decide (b = 1) || (decide (b = 2 ∨ b = 3) && (lg.decision s (.deal (b - 1))).isSome)) &&
      (F .dealRepeats || memberSet s (sts.map (·.1))) &&
      sts.all (fun x => stmtOk F (if F .dealUnsigned then fun _ _ => true else auth) s b x.1 x.2) &&
      decide ((if F .dealShort then s.f + 1 else s.t) ≤ (counted F s b sts).length)
  | .msg s j _ => lg.isOpen s && (F .echoAgain || (lg.decision s (.msg j)).isNone) &&
      decide (s.hd.kind = .sign) && decide (1 ≤ j ∧ j ≤ c.maxAttemptSets s)
  | .fix s acks => lg.isOpen s && (F .echoAgain || (lg.decision s .fix).isNone) && fixOk F auth s acks
  | .cert o js => lg.isOpen o.sid && (F .certUntested ||
      (decide (o.sid.hd.kind ≠ .sign) && signedBy auth o.sid.committee js (o.sid.f + 1) (.out o)))

end Ctx

end Gyre.Async
