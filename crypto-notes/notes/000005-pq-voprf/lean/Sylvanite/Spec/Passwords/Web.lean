import Sylvanite.Spec.Passwords.HardenGame
import Sylvanite.Spec.Passwords.Limit
/-! The host of the web server of hardening: ledger, store, and calls that may fail. -/
namespace Sylvanite.Pw.Web
open Final Harden

/-- An error of the protocol, or `none` for a failure of the host. -/
abbrev Why := Option Err

/-- A call of the store works, fails, or goes wrong: a read returns an empty record, a write lands but reports failure. -/
inductive Luck | works | fails | odd
  deriving DecidableEq

/-- The host during one step. `ledger` has the results of the ledger's calls in turn: a read returns the number, a
write succeeds, and `none` or the end of the list fails. `faults` says which calls of the generator and of Argon2id
fail. `written` has the numbers given to the ledger, and `stored` whether a record was written. -/
structure Desk where
  rate : Rate
  now : ℕ
  ledger : List (Option ℕ)
  (get swap : Luck)
  faults : List Bool
  records : Bytes → Option Bytes := fun _ => none
  written : List ℕ := []
  stored : Bool := false

variable {K St SK α : Type} (shape : Bytes → Option Shape)

abbrev Act (K St SK : Type) := ExceptT Why (StateT Desk (Hon K St SK))

/-- Runs `p` up to the first call that fails. -/
def faulty : Hon K St SK α → List Bool → Hon K St SK (Option α × List Bool)
  | .pure a, f => pure (some a, f)
  | .sample p k, f => .sample p fun x => faulty (k x) f
  | .query q k, f => match q, k with
    | .rand n, k => if f.headD false then pure (none, f.tail) else .query (.rand n) fun r => faulty (k r) f.tail
    | .hard c s y, k => if f.headD false then pure (none, f.tail) else .query (.hard c s y) fun r => faulty (k r) f.tail
    | q, k => .query q fun r => faulty (k r) f

def party (p : Party K St SK α) : Act K St SK α := fun d =>
  (fun o => (o.1.elim (.error none) (·.mapError some), { d with faults := o.2 })) <$> faulty p.run d.faults

def read : Act K St SK ℕ := fun d => pure (d.ledger.head?.join.elim (.error none) .ok, { d with ledger := d.ledger.tail })
def write (x : ℕ) : Act K St SK Unit := fun d =>
  pure (d.ledger.head?.join.elim (.error none) fun _ => .ok (), { d with ledger := d.ledger.tail, written := d.written ++ [x] })
def charged (old : ℕ) : Act K St SK (Except Err (ℕ × ℕ)) := fun d => pure (.ok (charge (d.rate, d.rate) (old, old) 1 d.now), d)
def fail (e : Err) : Act K St SK α := throw (some e)

def ready : Act K St SK Unit := do
  let old ← read
  let r ← charged old
  write old
  match r with | .ok _ => pure () | .error e => fail e

/-- The step `p` under the bound on refused answers. -/
def guarded (p : Party K St SK α) : Act K St SK α := do
  let old ← read
  match ← charged old with
  | .error e => write old; fail e
  | .ok new =>
    write new.1
    let r ← ExceptT.lift (party p).run
    if r matches .error (some .badServer) then pure () else
      discard (ExceptT.lift (do write ((← read) - (← get).rate.every) : Act K St SK Unit).run)
    ExceptT.mk (pure r)

def lookup (account : Bytes) : Act K St SK (Option Bytes) := fun d => pure (match d.get with
  | .works => .ok (d.records account)
  | .fails => .error none
  | .odd => .ok ((d.records account).map fun _ => []), d)

def swap (account : Bytes) (old : Option Bytes) (new : Bytes) : Act K St SK Unit := fun d => pure <|
  if d.swap = .fails then (.error none, d) else if d.records account ≠ old then (.error (some .conflict), d) else
  (if d.swap = .works then .ok () else .error none,
    { d with records := Function.update d.records account (some new), stored := true })

inductive Ask
  | enrol (account pw : Bytes)
  | check (account pw : Bytes)
  | change (account pw new : Bytes)

variable (w : Web K)

def usable (b : Bytes) : Bool := (Record.read.all b).toOption.any fun r => ((w.key :: w.older).lookup r.kref).isSome

end Sylvanite.Pw.Web
