import Sylvanite.TCB.Traces.PasswordsPorter
/-! The web server's machine (code/pw/src/porter.rs). Passwords, data keys and the decoy secret are secret. The store sees
names and records, so these are public from the call of the store on. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
/-- A call declassifies the name, and a write the new record. -/
structure Files where
  Self : Type
  inst : porter.Records Self
  d : (Self → Slice U8 → Trace) × (Self → Slice U8 → Option Bytes → Slice U8 → Trace) × Unit
  sd : (Self → Slice U8 → Sim (Res (Option Bytes) × Self)) ×
    (Self → Slice U8 → Option Bytes → Slice U8 → Sim (Res Unit × Self)) × Unit
  get : ∀ s s' a a', s = s' → RSlice Top a a' → F Eq (inst.get s a) (d.1 s a) (sd.1 s' a')
  swap : ∀ s s' a a' o o' x x', s = s' → RSlice Top a a' → o = o' → RSlice Top x x' →
    F Eq (inst.swap s a o x) (d.2.1 s a o x) (sd.2.1 s' a' o' x')
  marks : ∀ s a o x, pubs (d.1 s a) = [a.val.map UScalar.val] ∧
    pubs (d.2.1 s a o x) = [a.val.map UScalar.val, x.val.map UScalar.val]

def caller (v : porter.Visit) : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) := match v with
  | .Enrol a p => .inl (lenV a, lenV p)
  | .Check a p => .inr (.inl (lenV a, lenV p))
  | .Change a p n => .inr (.inr (lenV a, lenV p, lenV n))
def chore (p : Host) (e : porter.Errand p.State) := match e with
  | .Check w record retired new moves => (waiting p w, record, Sum.inl (retired, new.map lenV, moves))
  | .Set w secret old => (waiting p w, old, Sum.inr (lenV secret))
def renewal (n : porter.Renewal) := (lenV n.account, lenV n.password, n.handle, n.stale.map lenV, lenV n.secret, n.old)

end Sylvanite.Leak.Pw
