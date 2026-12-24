import Sylvanite.Spec.Passwords.Account
import Sylvanite.Spec.Passwords.Claims
/-!
Whether checks and changes show that a name has a record at the web server of hardening. The adversary answers all
messages, calls the web server, writes the ledger's entries, picks the host's faults by call and sees every action
but `Retired`, which `Door` counts and shows as `Denied`. It names accounts that have a record (world `false`) or none
(world `true`). Such a record has the key and costs of that time and a random handle, under which the adversary has seen
no message and holds nothing: a service that answered one, or whose journal is read, is not covered, and the quota of an
honest service is the subject of WebProbeQuota. The envelope comes from any program `past` of the handle and a string
`x`, which may hold keys and password. The game refuses the calls that do show the record: an enrolment (conflict), a
loss, an empty read, a call while the record's key is live but no longer current, and an answer while reads fail. The
decoy secret is drawn once and kept. Time is not shown; older costs show the record by time and memory. The chance that
a check passes is not bounded here, and one pass ends the claim.
-/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden Web Account

inductive Event
  | visit (v : Web.Ask)
  | renew (j : ℕ)
  | answer (j : ℕ) (r : Except Why Bytes)
  | lose (account : Bytes)
  | load (pk kref : Bytes)

inductive Seen | send (msg : Bytes) | passed | done (key : Bytes)
/-- The next step, the numbers written to the ledger, and whether a record was written. `none` if nothing ran or a key is
invalid; a valid key gives its reference. -/
abbrev Out := Option (Except Why Seen × List ℕ × Bool)

structure Box (K St : Type) where
  decoy : Bytes
  keys : List (Key K) := []
  records : Bytes → Option Bytes := fun _ => none
  jobs : List (Option (Account.Job St)) := []
  renewals : List (Option Renewal) := []

variable {K St SK : Type} (shape : Bytes → Option Shape)

def Box.after (s : Box K St) (o : Except Why (Next St) × Desk) : Out × Box K St :=
  let s := { s with records := o.2.records }
  let out (r : Except Why Seen) : Out := some (r, o.2.written, o.2.stored)
  match o.1 with
  | .ok (.send m j) => (out (.ok (.send m)), { s with jobs := s.jobs ++ [some j] })
  | .ok (.passed n) => (out (.ok .passed), { s with renewals := s.renewals ++ [some n] })
  | .ok (.done k) => (out (.ok (.done k)), s)
  | .error e => (out (.error e), s)

def Box.run (s : Box K St) (c : Cfg) (d : Desk) (p : Web K → Act K St SK (Next St)) : Hon K St SK (Out × Box K St) := do
  let .ok w ← ({ c with decoy := s.decoy }.web s.keys).run | pure (none, s)
  s.after <$> (p w).run { d with records := s.records, written := [], stored := false }

def serve (c : Cfg) (d : Desk) (e : Event) (s : Box K St) : Hon K St SK (Out × Box K St) := match e with
  | .visit v => s.run c d (begin shape · v)
  | .renew j => s.renewals[j]?.join.elim (pure (none, s)) fun n =>
    Box.run { s with renewals := s.renewals.set j none } c d (renew shape · n)
  | .answer j r => s.jobs[j]?.join.elim (pure (none, s)) fun job =>
    Box.run { s with jobs := s.jobs.set j none } c d fun _ => resume r job
  | .lose a => pure (none, { s with records := Function.update s.records a none })
  | .load pk kref => (fun k => (k.map fun _ => (.ok (.done kref), [], false),
      { s with keys := s.keys ++ k.toList.map (kref, ·) })) <$> Comp.ask (R := Call.Ans) (.oprf (.validate pk kref))

inductive Op (X : Type)
  | step (c : Cfg) (d : Desk) (e : Event)
  | seed (c : Cfg) (account : Bytes) (x : X)

abbrev Op.Ans {X} : Op X → Type
  | .step .. => Out
  | .seed .. => Unit

/-- The names used so far, the key references of those in question, and whether a check of one of them passed. -/
structure Watch where
  used : List Bytes := []
  asked : Bytes → Option Bytes := fun _ => none
  passed : Bool := false

def Event.name : Event → Option Bytes
  | .visit (.enrol a _) | .visit (.check a _) | .visit (.change a ..) | .lose a => some a
  | _ => none
def Event.tries : Event → Option Bytes
  | .visit (.check a _) | .visit (.change a ..) => some a
  | _ => none
def account : Account.Job St → Bytes | .check p .. | .set p .. => p.account
def Box.ref (s : Box K St) (i : ℕ) : Option Bytes := s.keys[i]?.map (·.1)

/-- An answer to a call on a name in question. -/
def ours (w : Watch) (s : Box K St) : Event → Bool
  | .answer j _ => s.jobs[j]?.join.any fun job => (w.asked (account job)).isSome
  | _ => false

def Watch.lets (w : Watch) (s : Box K St) (c : Cfg) (d : Desk) (e : Event) : Bool := !(ours w s e && d.get = .fails) &&
  e.name.all fun a =>
    (w.asked a).all fun k => e.tries.isSome ∧ d.get ≠ .odd ∧ (s.ref c.key = some k ∨ k ∉ c.older.filterMap s.ref)

/-- A check that opens reads the record again, so a conflict counts as a pass. -/
def opens : Except Why Seen → Bool
  | .ok _ | .error (some .conflict) => true
  | _ => false

/-- A seed carries the handle and the envelope. -/
def probe (b : Bool) : ∀ q : Op (Bytes × Bytes), Watch × Box K St → Hon K St SK (q.Ans × Watch × Box K St)
  | .step c d e, (w, s) => if !w.lets s c d e then pure (none, w, s) else
    (fun o => (o.1, { w with used := e.name.toList ++ w.used, passed := w.passed || ours w s e && o.1.any (opens ·.1) }, o.2)) <$>
      serve shape c d e s
  | .seed c a x, (w, s) => pure <| match s.ref c.key with
    | some k => match (Record.bytes ⟨k, x.1.take 32, c.stretch, (x.2 ++ List.replicate num(64 + digestBytes) 0).take num(64 + digestBytes)⟩).toOption with
      | some r => if a ∈ w.used ∨ !c.stretch.ok then ((), w, s) else
        ((), { w with used := a :: w.used, asked := Function.update w.asked a (some k) },
          if b then s else { s with records := Function.update s.records a (some r) })
      | none => ((), w, s)
    | none => ((), w, s)

def probing (b : Bool) (judge : Bool → Watch → Bool) : Game (Op (Bytes × Bytes)) Op.Ans Bool where
  σ K St _ := Watch × Box K St
  init := (fun d => ({}, { decoy := d })) <$> Comp.ask (R := Call.Ans) (.rand 32)
  step := probe shape b
  tick _ s := s
  judge x s := judge x s.1

variable {Leak : Type} {M : Model Bytes H}

/-- The adversary, whose seeds get their handle and envelope unseen. -/
noncomputable def unseen (past : Bytes → Bytes → Comp Bytes H Bytes) (A : Adv M Leak (Op Bytes) Op.Ans Bool) :
    Adv M Leak (Op (Bytes × Bytes)) Op.Ans Bool :=
  let call q := Model.call (M := M) (RG := SumR (Op.Ans (X := Bytes × Bytes)) fun _ : Unit => List Leak) q
  A.subst fun
    | .inl q => alone (Comp.ask q)
    | .inr (.inl (.step c d e)) => call (.inl (.step c d e))
    | .inr (.inl (.seed c a x)) => do
      let h ← Comp.coin (bytes 32)
      call (.inl (.seed c a (h, ← alone (hon (past x h)))))
    | .inr (.inr u) => call (.inr u)

def Op.weights : Weights (Op Bytes) := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, 0, 1, 2, 4, false⟩

/-- Until a check of such a name passes, the worlds differ by `δ`. -/
def Unsounded (Γ : Played M Leak) (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop := ∀ past A b, Op.weights.Bounds A b →
  adv (Γ (probing shape false fun x _ => x) (unseen past A)) (Γ (probing shape true fun x _ => x) (unseen past A)) ≤
    Γ (probing shape false fun _ w => w.passed) (unseen past A) true + δ (work b)

end Sylvanite.Pw.Probe
