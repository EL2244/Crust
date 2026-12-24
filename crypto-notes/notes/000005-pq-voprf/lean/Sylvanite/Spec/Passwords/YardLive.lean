import Sylvanite.Spec.Passwords.Yard
import Sylvanite.Spec.Passwords.Live
/-!
Wrong verdicts and liveness of the web server's machine, in the game of Yard and for all passwords. The notes follow
what the callers asked for and what the store holds when a call begins; at an answer the adversary decides, as in Yard,
whether the store still holds the call's record. `keeper` keeps the ledgers.
-/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Limit
variable [Raid.Channel]

/-- A waiting call: it sets `pw`, with `key` if that is to be kept; or it checks `pw` against `found`, the stored
record if it was read and its key is among the settings', and if it `leaves` has `next` to set. -/
structure Want where
  (account pw next : Bytes)
  sets : Bool
  leaves : Bool := false
  (key found : Option Bytes := none)

/-- A record that the machine stored. -/
structure Made where
  (account record pw key : Bytes)

/-- `left` has account, password and data key of each check that passed and left a password to set. -/
structure Notes where
  wants : List Want := []
  left : List (Bytes × Bytes × Bytes) := []
  made : List Made := []
  failed : Bool := false

def calm (d : Desk) : Prop := d.get = .works ∧ d.swap = .works ∧ true ∉ d.faults
def shown : Except Why Seen → Option Bytes | .ok (.passed k) | .ok (.done k) => some k | _ => none
def denied : Except Why Seen → Bool | .error (some .denied) => true | _ => false

namespace Notes
variable {K St SK : Type} (firm : Bool) (n : Notes) (s s' : State K St SK)
open Classical

/-- A first step gives no verdict. It blames neither host nor store if these work and the store holds what `fits`. -/
noncomputable def opens (d : Desk) (fits : Prop) (o : Out) (w : Want) : Notes := match o with
  | some (.ok (.send _), _) => { n with wants := n.wants ++ [w] }
  | some (r, _) => { n with
      failed := n.failed || denied r || r.isOk || decide (calm d ∧ gives d ∧ fits ∧ (r = .error none ∨ r = .error (some .conflict))) }
  | none => n

def test (c : Cfg) (d : Desk) (a : Bytes) (pw : Option Bytes) (new : Option (Option Bytes)) : Want :=
  let refs := (c.key :: c.older).filterMap fun i => s.book.keys[i]?.map Prod.fst
  { account := a, pw := (s.word pw).getD [], next := (s.word (new.getD pw)).getD [], sets := false
    leaves := new.isSome ∨ ((s.records a).bind (Record.read.all · |>.toOption)).any fun r =>
      some r.kref ≠ refs.head? ∨ r.stretch ≠ c.stretch
    found := (s.records a).filter fun y => d.get = .works ∧ (Record.read.all y).toOption.any (·.kref ∈ refs) }

def reads (a : Bytes) : Prop := ∀ y ∈ s.records a, (Record.read.all y).isOk

/-- The last step of `w`. The answer is `sound` unless the adversary gave it and the suite is not verifiable (`firm`).
The step is `due` if the service answered without an error, the ledger gave a unit and nothing failed. A first record
whose write is reported as failed is not noted. -/
noncomputable def closes (w : Want) (sound : Bool) (due : Prop) (r : Except Why Seen) (stored : Bool) : Notes :=
  let wrong (k : Bytes) := ∃ k' ∈ shown r, k' ≠ k
  if w.sets then { n with
    made := n.made ++ if stored ∧ sound then
      ((s'.records w.account).bind fun y => (⟨w.account, y, w.pw, ·⟩) <$> w.key.or (shown r)).toList else []
    failed := n.failed || denied r || decide ((∃ k ∈ w.key, wrong k) ∨ (r.isOk ∧ ¬ stored) ∨ due ∧ ¬ r.isOk) }
  else { n with
    left := n.left ++ match r with | .ok (.passed k) => [(w.account, w.next, k)] | _ => []
    failed := n.failed || decide (r.isOk ∧ (w.found = none ∨ (r matches .ok (.passed _)) ≠ w.leaves) ∨
      ∃ m ∈ n.made, some m.record = w.found ∧ if (m.account, m.pw) = (w.account, w.pw) then
        wrong m.key ∨ sound ∧ denied r ∨ due ∧ ¬ r.isOk else r.isOk) }

noncomputable def after : ∀ q : Op, q.Ans → Notes
  | .enrol _ d a pw, o => n.opens d (s.records a = none) o { account := a, pw := (s.word pw).getD [], next := [], sets := true }
  | .check c d a pw, o => n.opens d (reads s a) o (test s c d a pw none)
  | .change c d a pw new, o => n.opens d (reads s a) o (test s c d a pw (some new))
  | .renew _ d i, o => n.left[i]?.elim n fun x =>
    n.opens d True o { account := x.1, pw := x.2.1, next := [], sets := true, key := x.2.2 }
  | .answer d j src clash, (reply, some (r, _, stored)) => n.wants[j]?.elim n fun w =>
    n.closes s' w (firm || !(src matches .given _))
      ((∃ y, reply = some (.ok y) ∧ y.length < 2 ^ 23) ∧ gives d ∧ calm d ∧ !clash) r stored
  | _, _ => n
end Notes

variable (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) (firm : Bool)

/-- The adversary wins if the password of a record that was stored on sound answers, under a key of the
settings, is called wrong on a sound answer, gives another
data key, or does not open it when that is due; if another password or name opens it, or anything opens without a
record; if a change or a stale record leaves nothing to set; if a password is not set when that is due, or with another
key than the check before gave; or if a first step goes wrong as in `opens`. -/
noncomputable def failing : Game Op Op.Ans Unit :=
  (yard shape rates tenant fun _ _ => False).watch {} (fun q a s s' n => n.after firm s s' q a) Notes.failed

def Out.is (e : Err → Bool) : Out → Bool | some (.error (some x), _) => e x | _ => false
def refused : Out → Bool := Out.is (· matches .badServer)
def waited : Out → Bool := Out.is (· matches .limited _)

/-- The service's answers are honest, and each other answer is the adversary's. A wait that the service names is not
the ledger's. -/
def eye : Eye (failing shape rates tenant firm) where
  snub
    | .answer _ _ (.service _) _, a, _, _ => refused a.2
    | _, _, _, _ => False
  lied
    | .answer _ _ (.given _) _, a, _, _ => if refused a.2 then [0] else []
    | _, _, _, _ => []
  starved
    | .enrol .., a, _, _, x | .check .., a, _, _, x | .change .., a, _, _, x | .renew .., a, _, _, x => waited a ∧ ¬ x 0
    | .answer _ _ (.service _) _, a, _, _, x => a.1.any (·.isOk) ∧ waited a.2 ∧ ¬ x 0
    | .answer _ _ (.given _) _, a, _, _, x => waited a.2 ∧ ¬ x 0
    | _, _, _, _, _ => False

def Op.desk (f : Desk → Desk) : Op → Op
  | .enrol c d a pw => .enrol c (f d) a pw
  | .check c d a pw => .check c (f d) a pw
  | .change c d a pw new => .change c (f d) a pw new
  | .answer d j src clash => .answer (f d) j src clash
  | .renew c d i => .renew c (f d) i
  | q => q
omit [Raid.Channel] in
theorem Op.desk_ans (f) (q : Op) : (q.desk f).Ans = q.Ans := by cases q <;> rfl

/-- The numbers that a call wrote to the ledger. -/
def Op.written : ∀ q : Op, q.Ans → List ℕ
  | .enrol .., o | .check .., o | .change .., o | .renew .., o | .answer .., (_, o) => o.elim [] (·.2.1)
  | _, _ => []

variable (r : Rate) (u t₀ t₁ : ℕ)

/-- A ledger that holds `x`, does not fail, and returns at the second read the unit's charge (`ledger_cell`). -/
def holding (now x : ℕ) (d : Desk) : Desk :=
  { d with rate := r, now, ledger := [some x, some 0] ++
      (charge (r, r) (x, x) 1 now).toOption.elim [] fun n => [some n.1, some 0] }

/-- Each ledger holds the number that was written last. -/
def keeper : Front Op Op.Ans (Timed Op u t₀ t₁) (·.1.Ans) where
  ω := Fin u → ℕ
  init _ := 0
  step | (q, l, now), L => (fun a => let a := cast (q.desk_ans _) a
      (a, Function.update L l ((q.written a).getLastD (L l)))) <$> Comp.ask (R := Op.Ans) (q.desk (holding r now (L l)))

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (δ : Budget → ℝ≥0∞)

/-- With any results of the ledger, and behind `keeper` with the OPRF's term `o'`. -/
structure Sure (o' : Oprf M Leak) : Prop where
  heeded : ∀ rates tenant, (eye shape rates tenant firm).Heeded Γ o Op.weights δ
  live : ∀ rates tenant, (eye shape rates tenant firm).Live r Γ o' Op.weights δ (keeper r u t₀ t₁)

end Sylvanite.Pw.Yard
