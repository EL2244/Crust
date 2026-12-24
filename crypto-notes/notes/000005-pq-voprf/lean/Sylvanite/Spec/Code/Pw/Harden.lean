import Sylvanite.Spec.Code.Pw.Gate
import Sylvanite.Spec.Lemmas.Code.Pw.Login
import Sylvanite.Spec.Passwords.Harden
import Sylvanite.Gen.Pw.T.Harden
/-! Hardening. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {K St : Type}
def recordV (r : harden.Record) : Harden.Record := ⟨bV r.kref, bV r.handle, stretchV r.stretch, bV r.envelope⟩
def waitingV (p : harden.Waiting St) : Harden.Waiting St :=
  ⟨bV p.account, bV p.x, bV p.tag, recordV p.record, sessionsV p.states.val⟩
def openedV (o : harden.Opened) : Harden.Opened := ⟨bV o.secret, bV o.account, bV o.handle, o.stale.map bV⟩

/-- `w` holds the settings `v`. -/
structure WebIs (w : harden.Web K) (v : Harden.Web K) : Prop where
  tenant : bV w.tenant = v.tenant
  keys : keysV w.keys.val = v.key :: v.older
  stretch : stretchV w.stretch = v.stretch
  decoy : bV w.decoy = v.decoy
  small : Small w.decoy.val

structure WaitingWf (p : harden.Waiting St) : Prop where
  account : Small p.account.val
  x : Small p.x.val
  tag : Small p.tag.val
  kref : Small p.record.kref.val
  handle : p.record.handle.length = 32
  states : Fresh p.states.val

structure OpenedWf (o : harden.Opened) : Prop where
  secret : o.secret.length = 32
  account : Small o.account.val
  handle : o.handle.length = 32
  stale : ∀ x ∈ o.stale, Small x.val

end Sylvanite.Impl.Pw
