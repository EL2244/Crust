import Sylvanite.TCB.Traces.Passwords
/-!
The password layer (code/pw) with the library's SHAKE256, over any host that meets `Host`, with caches `Cache` and
quota tables `Table`, and what is public of each argument. Caches and quota tables are public, as in the games.
-/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
abbrev Bytes := alloc.vec.Vec U8

abbrev Res (α : Type) := core.result.Result α fail.Error

/-- What the protocols need of a host: simulators `sd` compute its traces `d` from lengths, from what it declassifies and from
`state` and `secret`, the public views of sessions and secret keys, which the host chooses. Its own state is secret.
`Plain.host` (Proof/Leak/PasswordsHost) models the library's host, with the views of api.rs. -/
structure Host where
  (Self Key State Secret V W : Type)
  inst : host.Host Self Key State Secret
  d : (Self → Usize → Trace) × (Self → stretch.Stretch → Slice U8 → Slice U8 → Trace) × (Self → Slice U8 → Trace) ×
    (Self → Key → Slice U8 → Slice U8 → Trace) × (Self → State → Slice U8 → Trace) ×
    (Self → Secret → Slice U8 → Slice U8 → Trace) × Unit
  sd : (Self → Usize → Sim (Res Bytes × Self)) × (Self → stretch.Stretch → Slice U8 → Slice U8 → Sim (Res Bytes × Self)) ×
    (Self → Slice U8 → Sim (Option host.Shape)) ×
    (Self → Key → Slice U8 → Slice U8 → Sim (Option (Bytes × State) × Self)) ×
    (Self → State → Slice U8 → Sim (Option Bytes × Self)) ×
    (Self → Secret → Slice U8 → Slice U8 → Sim (Option Bytes × Self)) × Unit
  state : State → V
  secret : Secret → W
  rand : ∀ h h' n n', n = n' →
    F (RProd (RRes (RVec Top) Eq) Top) (inst.rand h n) (d.1 h n) (sd.1 h' n')
  hard : ∀ h h' c c' s s' x x', c = c' → RSlice Top s s' → RSlice Top x x' →
    F (RProd (RRes (RVec Top) Eq) Top) (inst.hard h c s x) (d.2.1 h c s x) (sd.2.1 h' c' s' x')
  shape : ∀ h h' k k', k = k' → F Eq (inst.shape h k) (d.2.2.1 h k) (sd.2.2.1 h' k')
  blind : ∀ h h' k k' t t' x x', k = k' → t = t' → RSlice Top x x' →
    F (RProd (ROpt (RProd (RVec Top) (On state))) Top) (inst.blind h k t x) (d.2.2.2.1 h k t x) (sd.2.2.2.1 h' k' t' x')
  finalize : ∀ h h' s s' r r', On state s s' → r = r' →
    F (RProd (ROpt (RVec Top)) Top) (inst.finalize h s r) (d.2.2.2.2.1 h s r) (sd.2.2.2.2.1 h' s' r')
  evaluate : ∀ h h' k k' t t' r r', On secret k k' → t = t' → r = r' →
    F (RProd (ROpt (RVec Top)) Top) (inst.evaluate h k t r) (d.2.2.2.2.2.1 h k t r) (sd.2.2.2.2.2.1 h' k' t' r')

structure Cache where
  Self : Type
  inst : gate.Cache Self
  d : (Self → Slice U8 → Trace) × Unit
  sd : (Self → Slice U8 → Sim (Option Bytes)) × Unit
  get : ∀ s s' i i', s = s' → i = i' → F Eq (inst.get s i) (d.1 s i) (sd.1 s' i')
  quiet : ∀ s i, pubs (d.1 s i) = []
structure Table where
  Self : Type
  inst : quota.Table Self
  d : (Self → Slice U8 → Trace) × (Self → Slice U8 → Array U64 2#usize → Bool → Trace) × Unit
  sd : (Self → Slice U8 → Sim ((Array U64 2#usize × Bool) × Self)) ×
    (Self → Slice U8 → Array U64 2#usize → Bool → Sim (Res Unit × Self)) × Unit
  read : ∀ s s' i i', s = s' → i = i' → F Eq (inst.read s i) (d.1 s i) (sd.1 s' i')
  write : ∀ s s' i i' x x' c c', s = s' → i = i' → x = x' → c = c' →
    F Eq (inst.write s i x c) (d.2.1 s i x c) (sd.2.1 s' i' x' c')
  quiet : ∀ s i x c, pubs (d.1 s i) = [] ∧ pubs (d.2.1 s i x c) = []
/-! What is public of each argument. -/
section
variable (p : Host)
def named (n : host.Named p.Secret) := (n.kref, p.secret n.key)
def keys (k : Slice (host.Named p.Secret)) := mapS (named p) k
def sessions (s : alloc.vec.Vec (Option (session.Pending p.State))) :=
  mapV (Option.map fun x => (p.state x.state, x.len)) s
def web (w : harden.Web p.Key) := (w.tenant, w.keys, w.stretch, lenV w.decoy)
def waiting (w : harden.Waiting p.State) := (lenV w.account, lenV w.x, lenV w.tag, lenV w.record.kref, lenV w.record.handle,
  w.record.stretch, lenV w.record.envelope, sessions p w.states)
def opened (o : harden.Opened) := (lenV o.secret, lenV o.account, lenV o.handle, o.stale.map lenV)
end

end Sylvanite.Leak.Pw
