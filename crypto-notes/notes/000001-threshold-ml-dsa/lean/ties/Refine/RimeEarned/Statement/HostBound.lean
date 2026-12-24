import Refine.RimeEarned.Statement.Host
/-! # Histories of one sample host, from its start on

The counts are kept beside the host of the specification. Counted ties them to the replies. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Relation

namespace Host
/-- The number of sessions under gid at which a request passed the step. Such a session waited for the step in h, and it holds
one more reply at its place in h'. A stored reply, a wait and a refusal add no reply. -/
def passed (h h' : Host) (gid : Bytes) (step : ℕ) : ℕ := (h.slots.zip h'.slots).countP fun x =>
  x.1.gid = gid ∧ x.1.state.waits = step ∧ x.1.replies.length < x.2.replies.length
/-- The number of sessions under gid that a request added, which are the Commits that passed. -/
def begun (h h' : Host) (gid : Bytes) : ℕ := (h'.slots.drop h.slots.length).countP (·.gid = gid)
/-- The host, did and tr of the key that each gid names (no call changes this map), the sum of the grants under each key, and under
each gid the attempts that passed Commit, those that passed Open and the responses that were paid. -/
structure Ledger where (host : Host) (keyOf : Bytes → Bytes) (granted com att res : Bytes → ℕ)
def Ledger.new (machine process : Bytes) (limits : Limits) (keyOf : Bytes → Bytes) : Ledger :=
  ⟨.new machine process limits, keyOf, 0, 0, 0, 0⟩
/-- One call of the host. Each name of a key has the one row that rowOf gives and the one did and tr that the ledger gives. -/
inductive Call (φ : Fns) (rowOf : Bytes → Row) (w : Ledger) : Ledger → Prop
  | takeUp (a date) : a.g.ρ = rowOf a.g.gid → a.g.key = w.keyOf a.g.gid → Call φ rowOf w { w with host := (w.host.takeUp a date).2 }
  | «admit» (account) : Call φ rowOf w { w with host := (w.host.admit account).2 }
  | grant (account gid n) : Call φ rowOf w { w with
      host := (w.host.grant account gid n).2
      granted := fun key => w.granted key + if w.keyOf gid = key then (if (w.host.grant account gid n).1.isOk then n else 0) else 0 }
  | install (account gid b) : Call φ rowOf w { w with host := (w.host.install φ account gid b).2 }
  | approveMessage (gid ctx msg) : Call φ rowOf w { w with host := w.host.approveMessage gid ctx msg }
  | withdrawMessage (gid ctx msg) : Call φ rowOf w { w with host := w.host.withdrawMessage φ gid ctx msg }
  | approveSet (gid set) : Call φ rowOf w { w with host := w.host.approveSet gid set }
  | withdrawSet (gid set) : Call φ rowOf w { w with host := w.host.withdrawSet gid set }
  | expire (account cm) : Call φ rowOf w { w with host := w.host.expire account cm }
  | sweep (before) : Call φ rowOf w { w with host := w.host.sweep before }
  | request (account fresh now b h') : (w.host.request φ account fresh now b).2 = h' → Call φ rowOf w { w with
      host := h', com := fun gid => w.com gid + (rowOf gid).K * w.host.begun h' gid
      att := fun gid => w.att gid + (rowOf gid).K * w.host.passed h' gid 2
      res := fun gid => w.res gid + (b.length - 73) / 2 * w.host.passed h' gid 6 }
end Host
/-- A refusal counts nothing. A reply is the wait or a stored one, and leaves the host as it was, or else the request counts once,
at its step and under the gid of a session of the account that now stores this reply. -/
def Counted : Prop := ∀ φ (h : Host) account fresh now b, let r := h.request φ account fresh now b
  let count gid step := if step = 1 then h.begun r.2 gid else h.passed r.2 gid step
  let Stores (s : Host.Slot) reply := s.account = account ∧ (φ.H "filed" [b], reply) ∈ s.replies
  (∀ w, r.1 = .error w → ∀ gid step, count gid step = 0) ∧ ∀ reply, r.1 = .ok reply →
    r.2 = h ∧ (reply = wait φ b ∨ ∃ s ∈ h.slots, Stores s reply) ∨
    ∃ s ∈ r.2.slots, Stores s reply ∧ ∀ gid step, count gid step = if gid = s.gid ∧ step = num b 0 1 then 1 else 0
/-- The counts follow the replies. For one host from its start on, D times the responses under a gid are at most its opened
attempts, these are at most its committed attempts, and the committed attempts under any finite set of names of one key
are at most the sum of the grants under names of this key. -/
def Rationed : Prop := Counted ∧ ∀ φ (rowOf : Bytes → Row) machine process limits keyOf w,
  ReflTransGen (Host.Call φ rowOf) (.new machine process limits keyOf) w →
  (∀ gid, (rowOf gid).D * w.res gid ≤ w.att gid ∧ w.att gid ≤ w.com gid) ∧
  ∀ key (G : Finset Bytes), (∀ gid ∈ G, w.keyOf gid = key) → ∑ gid ∈ G, w.com gid ≤ w.granted key
end Refine.RimeEarned
