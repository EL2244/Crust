import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Spec.Math.Passwords.LimitDefs
import Sylvanite.Spec.Passwords.LiveWorks
/-! An honest story through the web server's machine, with its ledger, its store and the service's quota table carried
from call to call. Nothing fails, caches stay empty, calls run in turn, and nobody else uses the stores. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account
variable {K St SK : Type}

structure Home where
  ledger : ℕ
  records : Bytes → Option Bytes
  quota : Quota

abbrev Tale (K St SK : Type) := StateT Home (Party K St SK)

variable (shape : Bytes → Option Shape) (r : Rate) (rates : Rate × Rate) (tenant : Bytes) (keys : List (Key SK)) (t : ℕ × ℕ)

/-- A step of the machine at the time `now`. An error ends the story. -/
def act (now : ℕ) (p : Act K St SK (Next St)) : Tale K St SK (Next St) := fun s => do
  let o ← ExceptT.lift (p.run (holding r now s.ledger ⟨r, now, [], .works, .works, [], s.records, [], false⟩))
  pure (← lift (o.1.mapError (·.getD .oprf)), { s with ledger := o.2.written.getLastD s.ledger, records := o.2.records })

def answer (msg : Bytes) : Tale K St SK Bytes := fun s => do
  let o ← serve shape keys (fun _ => none) rates tenant msg t.1 false s.quota
  pure (← need .oprf o.1, { s with quota := o.2.2 })

/-- The first step, the service's answer and the last step. `t` holds the times of the service and of the web server. -/
def visit (first : Act K St SK (Next St)) : Tale K St SK (Next St) := do
  let .send m job ← act r t.2 first | throw .malformed
  act r t.2 (resume (.ok (← answer shape rates tenant keys t m)) job)

/-- Enrol under `old` and log in; log in while `new` and `old` are live, which leaves a move, and move; under `new`
alone, change the password to `pw'` and log in with it. The result says that all steps gave the first data key, that
the move names a handle and took the new key and costs, that the change has no handle yet, and that at the end the
ledger has only followed the clock and no other record changed. -/
def story (t : ℕ → ℕ × ℕ) (account decoy pw pw' : Bytes) (old new : Login.Both K SK) (s : Home) : Party K St SK Prop :=
  let (a, b) : Key K × Key K := ((old.kref, old.pk), (new.kref, new.pk))
  let (x, y) : Key SK × Key SK := ((old.kref, old.sk), (new.kref, new.sk))
  let (w₁, w₂, w₃) : Web K × Web K × Web K := (⟨tenant, a, [], old.stretch, decoy⟩,
    ⟨tenant, b, [a], new.stretch, decoy⟩, ⟨tenant, b, [], new.stretch, decoy⟩)
  StateT.run' (s := s) do
    let .done k ← visit shape r rates tenant [x] (t 0) (begin shape w₁ (.enrol account pw)) | pure False
    let .done k₁ ← visit shape r rates tenant [x] (t 1) (begin shape w₁ (.check account pw)) | pure False
    let .passed n ← visit shape r rates tenant [y, x] (t 2) (begin shape w₂ (.check account pw)) | pure False
    let .done k₃ ← visit shape r rates tenant [y, x] (t 3) (renew shape w₂ n) | pure False
    let moved := ((← get).records account).bind (Record.read.all · |>.toOption)
    let .passed n' ← visit shape r rates tenant [y] (t 4) (begin shape w₃ (.change account pw pw')) | pure False
    let .done k₅ ← visit shape r rates tenant [y] (t 5) (renew shape w₃ n') | pure False
    let .done k₆ ← visit shape r rates tenant [y] (t 6) (begin shape w₃ (.check account pw')) | pure False
    let s' ← get
    pure ((∀ z ∈ [k₁, n.secret, k₃, n'.secret, k₅, k₆], z = k) ∧ n.handle.isSome ∧ n'.handle = none ∧
      (∃ m ∈ moved, m.kref = new.kref ∧ m.stretch = new.stretch) ∧ s'.ledger = max s.ledger (t 6).2 ∧
      ∀ z ≠ account, s'.records z = s.records z)

end Sylvanite.Pw.Yard
