import Sylvanite.Spec.Passwords.WebProbe
import Sylvanite.Spec.Passwords.Front
/-!
The game of WebProbe behind the quota of an honest service. In WebProbe the adversary is the service and holds nothing
under the handle of a record in question. An honest service does: it has charged the handle for the call that set the
password. Here a layer keeps the service's table and refuses an answer when the quota does; the answers that it lets
through are still the adversary's. A seed names the entry that the record's history has left, and in the world with the
record this entry counts in every call on the name, since these calls go out under the record's handle. The layer makes
such calls wait until the entry has refilled; Witness/PwProbeQuota shows the record without the wait.

The table is kept by tenant and handle (the library keeps it by a hash of both). The adversary says when it is full, and a
full table then holds only entries that have not refilled (the library drops the others at most once a minute). The
number of entries is not modelled.
-/
namespace Sylvanite.Pw.Probe
open Final Harden Web

/-- The service at a message: its clock, the units that the message costs, and whether its table is full. -/
structure Gate where
  (now units : ℕ)
  full : Bool

/-- The entry has not refilled. -/
def live (e : ℕ × ℕ) (now : ℕ) : Bool := now < max e.1 e.2

/-- `spend` on the entry `old`. -/
def spendEntry (r : Rate × Rate) (g : Gate) (old : ℕ × ℕ) : Except Err (ℕ × ℕ) := do
  let new ← charge r old g.units g.now
  if g.full && !live old g.now then throw (.limited 60) else pure new

/-- The table, the entries that the seeds name, and for each message the name tried, the tenant and the handle. -/
structure Meter where
  table : Bytes × Bytes → ℕ × ℕ := fun _ => (0, 0)
  left : Bytes → ℕ × ℕ := fun _ => (0, 0)
  sent : List (Option Bytes × Bytes × Bytes) := []

def Meter.note (m : Meter) (c : Cfg) (e : Event) : Out → Meter
  | some (.ok (.send msg), _) => { m with sent := m.sent ++ [(e.tries, c.tenant, msg.take 32)] }
  | _ => m

abbrev Gated (X : Type) := Gate × Op (X × ℕ × ℕ)
def Gated.weights : Weights (Gated Bytes) := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, 0, 1, 2, 4, false⟩

/-- The quota at rates `r` in world `b`. The claim has `wait = true`. -/
def quota {X : Type} (r : Rate × Rate) (wait b : Bool) : Front (Op X) Op.Ans (Gated X) (·.2.Ans) where
  ω := Meter
  init := {}
  step
    | (_, .seed c a (x, e)), m => (·, { m with left := Function.update m.left a e }) <$> Comp.ask (R := Op.Ans) (.seed c a x)
    | (g, .step c d (.answer j y)), m =>
      let answer y := Comp.ask (R := Op.Ans) (.step c d (.answer j y) : Op X)
      m.sent[j]?.elim (pure (none, m)) fun (a, k) =>
        let e := a.elim (0, 0) m.left
        if wait && live e g.now then pure (none, m) else
        match spendEntry r g (if b then m.table k else (max (m.table k).1 e.1, max (m.table k).2 e.2)) with
        | .error x => (·, m) <$> answer (.error (some x))
        | .ok new => (·, { m with table := Function.update m.table k new }) <$> answer y
    | (_, .step c d e), m => (fun o => (o, m.note c e o)) <$> Comp.ask (R := Op.Ans) (.step c d e)

end Sylvanite.Pw.Probe
