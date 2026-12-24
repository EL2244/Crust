import Sylvanite.Spec.Passwords.Web
/-! The web server of hardening as a machine (code/pw/src/porter.rs), over the host of Spec/Passwords/Web. -/
namespace Sylvanite.Pw.Account
open Final Harden Web

/-- A move (a renewal in SPEC.md) keeps the password and its handle; a change has no handle yet. -/
structure Renewal where
  (account pw : Bytes)
  (handle stale : Option Bytes)
  (secret old : Bytes)

inductive Job (St : Type)
  | check (p : Waiting St) (record new : Option Bytes) (moves : Bool)
  | set (p : Waiting St) (secret : Bytes) (old : Option Bytes)

/-- A message for the service, a check that left a password to set, or the data key. -/
inductive Next (St : Type)
  | send (msg : Bytes) (job : Job St)
  | passed (n : Renewal)
  | done (key : Bytes)

variable {K St SK : Type} (shape : Bytes → Option Shape) (w : Web K)

def set (account pw : Bytes) (keep old : Option Bytes) : Act K St SK (Next St) :=
  (fun o => .send o.1 (.set o.2.1 o.2.2 old)) <$> party (enrol shape w account pw keep)

def test (account pw : Bytes) (new : Option Bytes) : Act K St SK (Next St) := do
  let closed (record : Option Bytes) : Act K St SK (Next St) :=
    (fun o => .send o.1 (.check o.2.1 none none false)) <$> party (verify shape w account pw record)
  let some b ← lookup account | closed none
  let .ok r := Record.read.all b | throw none
  if ((w.key :: w.older).lookup r.kref).isSome then
    (fun o => .send o.1 (.check o.2.1 (some b) (new.or (if o.2.2 then some pw else none)) new.isNone)) <$>
      party (verify shape w account pw (some b))
  else closed (some (← party (lift (w.blank r.handle).bytes)))

def begin (a : Web.Ask) : Act K St SK (Next St) := do
  let strings := match a with
    | .enrol a p | .check a p => [a, p]
    | .change a p n => [a, p, n]
  if strings.any (2 ^ 20 ≤ ·.length) then fail .malformed
  ready
  match a with
  | .enrol account pw => if (← lookup account).isSome then fail .conflict else set shape w account pw none none
  | .check account pw => test shape w account pw none
  | .change account pw new => test shape w account pw (some new)

def move (n : Renewal) (handle : Bytes) : Act K St SK (Next St) :=
  (fun o => .send o.1 (.set o.2.1 o.2.2 (some n.old))) <$> party (rekey shape w ⟨n.secret, n.account, handle, n.stale⟩)

def renew (n : Renewal) : Act K St SK (Next St) := do
  ready
  n.handle.elim (set shape w n.account n.pw (some n.secret) (some n.old)) (move shape w n)

/-- An error of the service is no verdict. -/
def heard : Except Why Bytes → Act K St SK Bytes
  | .ok a => if a.length < 2 ^ 23 then pure a else throw none
  | .error (some (.limited s)) => fail (.limited s)
  | .error _ => throw none

def resume (answer : Except Why Bytes) : Job St → Act K St SK (Next St)
  | .check p record new moves => do
    let o ← guarded (verified p moves (← heard answer))
    let some old := record | fail .denied
    if (← lookup p.account) ≠ some old then fail .conflict
    pure (new.elim (.done o.secret) fun pw => .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩)
  | .set p secret old => do
    swap p.account old (← guarded (enrolled p secret (← heard answer)))
    pure (.done secret)

end Sylvanite.Pw.Account
