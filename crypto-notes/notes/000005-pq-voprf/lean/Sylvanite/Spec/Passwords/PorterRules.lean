import Sylvanite.Spec.Passwords.WebProbe
import Sylvanite.Spec.Passwords.Live
/-!
Rules that the web server's machine keeps on a store that compares and swaps, whatever the order of calls, the answers,
the faults, the deletions and the planted records. Steps run in turn. The adversary wins if one step breaks a rule.
That no call or move begun on the old record passes or is stored once a change has ended well follows only if the new
record differs and the old one is not put back; it differs up to a repeat of random bytes (argued). Not judged, but read
off Account and Harden: the password and handle of a new record, and the key that a check returns. That a record
opens to no other password is binding.
-/
namespace Sylvanite.Pw.Rules
open Final Harden Web Account Probe

/-- The functions of the machine. -/
structure Machine where
  begin : ∀ {K St SK}, (Bytes → Option Shape) → Web K → Web.Ask → Act K St SK (Next St)
  renew : ∀ {K St SK}, (Bytes → Option Shape) → Web K → Renewal → Act K St SK (Next St)
  resume : ∀ {K St SK}, Except Why Bytes → Account.Job St → Act K St SK (Next St)
def shipped : Machine := ⟨Account.begin, Account.renew, Account.resume⟩

inductive Op
  | step (c : Cfg) (d : Desk) (e : Event)
  | plant (account record : Bytes)

abbrev Op.Ans : Op → Type
  | .step .. => Out
  | .plant .. => Unit

/-- The visit that a message or a renewal comes from. -/
inductive Aim | enrol | check | change (new : Bytes)
def aim : Web.Ask → Aim | .enrol .. => .enrol | .check .. => .check | .change _ _ new => .change new

/-- The aims, by number. -/
structure Notes where
  (jobs renewals : ℕ → Aim := fun _ => .enrol)
  broken : Bool := false

variable {K St SK : Type} (shape : Bytes → Option Shape) (m : Machine)

/-- `Probe.serve` with the functions of `m`. -/
def serve (c : Cfg) (d : Desk) (e : Event) (s : Box K St) : Hon K St SK (Out × Box K St) := match e with
  | .visit v => s.run c d (m.begin shape · v)
  | .renew j => s.renewals[j]?.join.elim (pure (none, s)) fun n =>
    Box.run { s with renewals := s.renewals.set j none } c d (m.renew shape · n)
  | .answer j r => s.jobs[j]?.join.elim (pure (none, s)) fun job =>
    Box.run { s with jobs := s.jobs.set j none } c d fun _ => m.resume r job
  | e => Probe.serve shape c d e s

def Notes.add (n : Notes) (s : Box K St) : Event → Notes
  | .visit v => { n with jobs := Function.update n.jobs s.jobs.length (aim v) }
  | .renew i => { n with jobs := Function.update n.jobs s.jobs.length (n.renewals i) }
  | .answer j _ => { n with renewals := Function.update n.renewals s.renewals.length (n.jobs j) }
  | _ => n

/-- `y` has the key, handle and costs of the call. -/
def Made (p : Waiting St) (y : Bytes) : Prop := ∃ e, { p.record with envelope := e }.bytes = .ok y
def HandleOf (b h : Bytes) : Prop := ∃ r, Record.read.all b = .ok r ∧ r.handle = h

/-- An enrolment sets a record where there is none. Other visits check, against the stored record if against any. -/
def Fits (stored : Option Bytes) : Aim → Account.Job St → Prop
  | .enrol, .set _ _ old => stored = none ∧ old = none
  | .check, .check p record .. | .change _, .check p record .. =>
    ∀ b ∈ record, stored = some b ∧ Record.read.all b = .ok p.record
  | _, _ => False

/-- The rules for a step from `s` to `s'` that shows `o`. -/
def Keeps (n : Notes) (s : Box K St) (e : Event) (o : Out) (s' : Box K St) : Prop :=
  let ok := o.any (·.1.isOk)
  match e with
  | .answer j r => match s.jobs[j]?.join with
    -- A check passes only on an answer and on the record that is stored now. A change is not done yet: it leaves the new password to set.
    | some (.check p record ..) => s'.records = s.records ∧ (ok → r.isOk ∧ record.isSome ∧ s.records p.account = record ∧
        ((∃ k, o.map (·.1) = some (.ok (.done k)) ∧ ∀ new, n.jobs j ≠ .change new) ∨
        o.map (·.1) = some (.ok .passed) ∧ ∃ x, s'.renewals = s.renewals ++ [some x] ∧ x.account = p.account ∧
          some x.old = record ∧ (n.jobs j = .check → x.handle = some p.record.handle) ∧ ∀ new, n.jobs j = .change new → x.pw = new ∧ x.handle = none))
    -- A record is written only in place of the one that its call began on, and success means that it is written.
    -- A write needs an answer and shows success or a failure of the host. A move keeps the handle.
    | some (.set p k old) => (s'.records = s.records ∧ ¬ ok) ∨ s.records p.account = old ∧ ∃ y, Made p y ∧
        s'.records = Function.update s.records p.account (some y) ∧ (ok → o.map (·.1) = some (.ok (.done k))) ∧
        r.isOk ∧ (ok ∨ o.map (·.1) = some (.error none)) ∧ (n.jobs j = .check → ∃ b ∈ old, HandleOf b p.record.handle)
    | none => s'.records = s.records
  -- A renewal is for its account and record, and a move goes out under the record's handle.
  | .renew i => s'.records = s.records ∧ (ok → ∃ x ∈ s.renewals[i]?.join, ∃ msg p, o.map (·.1) = some (.ok (.send msg)) ∧
      s'.jobs = s.jobs ++ [some (.set p x.secret (some x.old))] ∧ p.account = x.account ∧
      (n.renewals i = .check → HandleOf x.old (msg.take 32)))
  | .visit v => s'.records = s.records ∧ (ok → ∃ job, s'.jobs = s.jobs ++ [some job] ∧ s'.renewals = s.renewals ∧
      some (account job) = (Event.visit v).name ∧ Fits (s.records (account job)) (aim v) job)
  | .lose _ => True
  | .load .. => s'.records = s.records

open Classical in
noncomputable def game : Game Op Op.Ans Unit where
  σ K St _ := Notes × Box K St
  init := (fun d => ({}, { decoy := d })) <$> Comp.ask (R := Call.Ans) (.rand 32)
  step
    | .step c d e, (n, s) => (fun o => (o.1, { n.add s e with broken := n.broken || !decide (Keeps n s e o.1 o.2) }, o.2)) <$>
        serve shape m c d e s
    | .plant a y, (n, s) => pure ((), n, { s with records := Function.update s.records a (some y) })
  tick _ s := s
  judge _ s := s.1.broken

/-- A call that begins to set a password under another key or other costs than the settings name. -/
def behind : Op → (s s' : Box K St) → Bool
  | .step c .., s, s' => (s'.jobs.drop s.jobs.length).any fun
    | some (.set p ..) => some p.record.kref ≠ s.ref c.key ∨ p.record.stretch ≠ c.stretch
    | _ => false
  | _, _, _ => false

/-- The game of the rules, which the adversary also wins by such a call. -/
noncomputable def current : Game Op Op.Ans Unit :=
  (game shape m).watch false (fun q _ s s' x => x || behind q s.2 s'.2) id

end Sylvanite.Pw.Rules
