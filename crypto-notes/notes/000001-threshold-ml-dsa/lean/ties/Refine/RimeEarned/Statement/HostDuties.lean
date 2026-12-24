import Refine.RimeEarned.Statement.HostOnce
/-! # Duties of the sample host (section 10 of specs/rime-earned.md)

The claims hold for one host of the specification and for all functions. A place is an index in the list of sessions. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Relation Host

/-- Calls lead from a new host with these limits to h. -/
def Reached (φ : Fns) (limits : Host.Limits) (h : Host) : Prop := ∃ rowOf machine process w₀ w,
  w₀.host = .new machine process limits ∧ ReflTransGen (Host.Call φ rowOf) w₀ w ∧ w.host = h
/-- The signer set of a state that has passed Open. -/
def Host.State.set : State → Option ℕ
  | .opened d => some d.set | .refined d => some d.set | .revealed d => some d.set | .flagged d => some d.set | _ => none
/-- The context and the message are approved for the key of the session, the session is filed under them, and they fix mu while it waits
for Sign. -/
def Host.Consents (φ : Fns) (h : Host) (s : Slot) : Prop := ∃ ctx msg, (s.gid, ctx, msg) ∈ h.messages ∧
  s.message = some (φ.H "filed" [ctx, msg]) ∧ ∀ v, s.state = .revealed v → ∃ x ∈ h.proc.key s.gid, v.mu = x.a.g.mu φ ctx msg
/-- A request passes Open only for an approved set and a file of the account, and Reveal only for an approved context and message.
In each reached host these approvals stand for each session that has passed the step and has not ended. -/
def Approved : Prop :=
  (∀ φ (h : Host) account fresh now b (i : ℕ), ∀ s ∈ h.slots[i]?, ∀ s' ∈ (h.request φ account fresh now b).2.slots[i]?,
    (∀ d o, s.state = .committed d → s'.state = .opened o → (s.gid, o.set) ∈ h.sets ∧
      ∃ c ∈ h.callers, c.account = account ∧ ∃ F ∈ c.files, F.gid = s.gid ∧ F.fd = o.fd) ∧
    ∀ d v, s.state = .refined d → s'.state = .revealed v → s'.gid = s.gid ∧ h.Consents φ s') ∧
  ∀ φ limits h, Reached φ limits h → ∀ s ∈ h.slots,
    (∀ set ∈ s.state.set, s.set = set ∧ (s.gid, set) ∈ h.sets) ∧ (5 ≤ s.state.waits → h.Consents φ s)
/-- After a withdrawal the approval is gone, and no session is left that holds the set or is filed under the message. -/
def Withdrawn : Prop := ∀ φ limits h gid, Reached φ limits h →
  (∀ set, let h' := h.withdrawSet gid set; (gid, set) ∉ h'.sets ∧ ∀ s ∈ h'.slots, s.gid = gid → s.state.set ≠ some set) ∧
  ∀ ctx msg, let h' := h.withdrawMessage φ gid ctx msg
    (gid, ctx, msg) ∉ h'.messages ∧ ∀ s ∈ h'.slots, s.gid = gid → s.message ≠ some (φ.H "filed" [ctx, msg])
/-- A refusal adds no session and no reply, and a session whose credit does not cover the request (E1) stays as it was. -/
def Unstored : Prop := ∀ φ (h : Host) account fresh now b (i : ℕ), let r := h.request φ account fresh now b
  ∀ s' ∈ r.2.slots[i]?, (∀ w, r.1 = .error w → ∃ s ∈ h.slots[i]?, s'.replies = s.replies) ∧
    ∀ s ∈ h.slots[i]?, ∀ f, s.state = .flagged f → account = f.owner.account →
      ¬ h.proc.Covers f.owner.gid account ((b.length - 73) / 2) → s' = s
/-- The limits on accounts, and on the sessions and the files of one account, hold in each reached host, and a request longer than
the limit allows changes nothing. -/
def Limited : Prop := ∀ φ limits h, Reached φ limits h → h.callers.length ≤ limits.accounts ∧
  (∀ account, h.sessions account ≤ limits.sessions) ∧ (∀ c ∈ h.callers, c.files.length ≤ limits.files) ∧
  ∀ account fresh now b, limits.bytes < b.length → ∃ w, h.request φ account fresh now b = (.error w, h)
/-- A fault in a request ends the host, which runs no load. A host that has ended holds no key and no session, refuses each request, account, key, grant and file,
and stays ended. -/
def Halts : Prop :=
  (∀ φ (h : Host) account fresh now b, let r := h.request φ account fresh now b; r.1 = .error .fault → r.2.ended) ∧
  ∀ φ limits h, Reached φ limits h → h.ended → h.proc.keys = [] ∧ h.slots = [] ∧ (∀ a date, h.takeUp a date = (false, h)) ∧
    (∀ account, h.admit account = (.error .refused, h) ∧ (∀ gid n, h.grant account gid n = (.error .refused, h)) ∧
      (∀ gid b, h.install φ account gid b = (.error .refused, h)) ∧
      ∀ fresh now b, h.request φ account fresh now b = (.error .refused, h)) ∧
    ∀ rowOf w w', w.host = h → Host.Call φ rowOf w w' → w'.host.ended
/-- The account has a ration under the key. -/
def Host.Has (h : Host) (account key : Bytes) : Prop := ∃ c ∈ h.callers, c.account = account ∧ (c.ration key).isSome
/-- A file is installed and a session begins only for an account with a ration under the key, and an account gets such a ration
only by a grant to it under a name of this key. -/
def Named : Prop :=
  (∀ φ (h : Host) account gid b fd, (h.install φ account gid b).1 = .ok fd → ∃ x ∈ h.proc.key gid, h.Has account x.a.g.key) ∧
  (∀ φ (h : Host) account fresh now b gid, h.begun (h.request φ account fresh now b).2 gid ≠ 0 →
    ∃ x ∈ h.proc.key gid, h.Has account x.a.g.key) ∧
  ∀ φ rowOf w w' account key, Host.Call φ rowOf w w' → w'.host.Has account key → w.host.Has account key ∨
    ∃ gid n, ∃ x ∈ w.host.proc.key gid, x.a.g.key = key ∧ w'.host = (w.host.grant account gid n).2
/-- The duties that the host of the specification meets. -/
def Duties : Prop := Approved ∧ Withdrawn ∧ Unstored ∧ Limited ∧ Halts ∧ Named ∧ SingleUse
end Refine.RimeEarned
