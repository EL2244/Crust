import Refine.RimeEarned.Statement.Session
/-! # The sample host of host.rs, for section 10

The host holds one process. It files accounts with their rations and files, sessions with their states and replies, and the
approvals of the application. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped
variable (φ : Fns)

/-- The name of a key in the rations. Under IsGroup both parts have 64 bytes, so that it tells did and tr. A dealer can copy a
public key, so tr alone names no key, and one public key under two descriptions has two rations. -/
def Group.key (g : Group) : Bytes := g.did ++ g.tr
namespace Host
inductive State
  | committed (d : Committed) | opened (d : Opened) | refined (d : Refined) | revealed (d : Revealed) | flagged (d : Flagged) | ended
/-- The step that the state waits for, or 0. -/
def State.waits : State → ℕ | .committed _ => 2 | .opened _ => 3 | .refined _ => 4 | .revealed _ => 5 | .flagged _ => 6 | .ended => 0
/-- A session, with its set from Open on, the digest of its message from Reveal on, and each reply under the digest of its
request. touched is the time of its last step that passed. -/
structure Slot where
  (account gid cm : Bytes) (touched set : ℕ) (message : Option Bytes) (state : State) (replies : List (Bytes × Bytes))
instance : Inhabited Slot := ⟨[], [], [], 0, 0, none, .ended, []⟩
/-- An admitted account with its files. Under each key for which it has had a grant, ration gives the attempts that it may still
commit to. -/
structure Caller where (account : Bytes) (ration : (key : Bytes) → Option ℕ) (files : List File) deriving Inhabited
def Caller.put (c : Caller) (key : Bytes) (n : ℕ) : Caller := { c with ration := fun t => if t = key then some n else c.ration t }
/-- The bounds on accounts, on the sessions and the files of one account, and on the bytes of a request. -/
structure Limits where (accounts sessions files bytes : ℕ)
end Host
structure Host where
  (proc : Process) (limits : Host.Limits) (callers : List Host.Caller) (slots : List Host.Slot)
  (messages : List (Bytes × Bytes × Bytes)) (sets : List (Bytes × ℕ)) (ended : Bool)
def Step.map {α β : Type} (f : α → β) : Step α → Step β
  | .next x b => .next (f x) b | .stranger => .stranger | .wait b => .wait b | .ended w => .ended w

namespace Host
def new (machine process : Bytes) (limits : Limits) : Host := ⟨.new machine process, limits, [], [], [], [], false⟩
variable (h : Host) (account gid : Bytes)
/-- A call that refuses leaves the host as it was. -/
def tries {α : Type} : Except Why (α × Host) → Except Why α × Host | .ok x => (.ok x.1, x.2) | .error w => (.error w, h)
def takeUp (a : Signer) (date : ℕ) : Bool × Host :=
  if h.ended then (false, h) else ((h.proc.takeUp a date).1, { h with proc := (h.proc.takeUp a date).2 })

/-! ## Accounts and files -/
/-- The place of an admitted account. -/
def caller : Option ℕ := h.callers.findIdx? (·.account = account)
def «admit» : Except Why Unit × Host := h.tries <| if (h.caller account).isSome then pure ((), h) else do
  need (h.callers.length < h.limits.accounts) .refused
  pure ((), { h with callers := h.callers ++ [⟨account, fun _ => none, []⟩], proc := h.proc.admit account })
/-- A grant names a held key, and sets the ration under it. -/
def grant (attempts : ℕ) : Except Why Unit × Host := h.tries do
  let a ← must .refused (h.caller account); let x ← must .refused (h.proc.key gid)
  pure ((), { h with callers := h.callers.modify a (·.put x.a.g.key attempts) })
/-- A file of the account at place a. -/
def file (a : ℕ) (gid fd : Bytes) : Option File := h.callers[a]!.files.find? fun F => F.gid = gid ∧ F.fd = fd
/-- No session of the account waits for the file. -/
def Free (F : File) : Prop := ∀ s ∈ h.slots, s.account = account → ∀ d, s.state = .opened d → d.fd ≠ F.fd
/-- The account needs a ration under the key. If its files are at their bound, the oldest free one leaves. -/
def install (b : Bytes) : Except Why Bytes × Host := h.tries do
  let a ← must .refused (h.caller account); let x ← must .refused (h.proc.key gid)
  need (h.callers[a]!.ration x.a.g.key).isSome .refused; let F ← RimeEarned.install φ x.a.g b
  let files := h.callers[a]!.files; let full := h.limits.files ≤ files.length
  if (h.file a gid F.fd).isSome then pure (F.fd, h) else do
    need (full → ∃ E ∈ files, h.Free account E) .refused
    let kept := if full then files.eraseP (h.Free account ·) else files
    pure (F.fd, { h with callers := h.callers.modify a ({ · with files := kept ++ [F] }) })

/-! ## Approvals, and calls that drop sessions -/
def approveMessage (ctx msg : Bytes) : Host := { h with messages := h.messages ++ [(gid, ctx, msg)] }
def withdrawMessage (ctx msg : Bytes) : Host := { h with
  slots := h.slots.filter fun s => ¬ (s.gid = gid ∧ s.message = some (φ.H "filed" [ctx, msg]))
  messages := h.messages.filter (· ≠ (gid, ctx, msg)) }
def approveSet (set : ℕ) : Host := if (gid, set) ∈ h.sets then h else { h with sets := h.sets ++ [(gid, set)] }
def withdrawSet (set : ℕ) : Host :=
  { h with slots := h.slots.filter fun s => ¬ (s.gid = gid ∧ s.set = set), sets := h.sets.filter (· ≠ (gid, set)) }
def sessions : ℕ := h.slots.countP (·.account = account)
def expire (cm : Bytes) : Host := { h with slots := h.slots.filter fun s => ¬ (s.cm = cm ∧ s.account = account) }
def sweep (before : ℕ) : Host := { h with slots := h.slots.filter (before ≤ ·.touched) }

/-! ## Requests -/
/-- Commit needs a later second than the date of the key, room and a ration under the key, which it spends before it draws. -/
def commit (a : ℕ) (fresh : Bytes) (now : ℕ) (b : Bytes) : Except Why Bytes × Host :=
  match h.proc.key gid with
  | none => (.error .refused, h)
  | some x =>
    if h.limits.sessions ≤ h.sessions account ∨ (∀ n ∈ h.callers[a]!.ration x.a.g.key, n < x.a.g.ρ.K) ∨ now ≤ x.date then
      (.error .refused, h) else
    let r := RimeEarned.commit φ h.proc account fresh b
    let h' := { h with proc := r.2, callers := h.callers.modify a fun c => c.put x.a.g.key ((c.ration x.a.g.key).getD 0 - x.a.g.ρ.K) }
    h'.tries <| r.1.map fun (d, reply) => (reply, { h' with
      slots := h.slots ++ [⟨account, gid, d.owner.cm, now, 0, none, .committed d, [(φ.H "filed" [b], reply)]⟩] })
def row : Option Row := (h.proc.key gid).map (·.a.g.ρ)
/-- The step that a state waits for. Open needs an approval of the set and the file, and a lack leaves the state, as a stranger
does. Refine needs the file and Reveal an approval of the message, and a lack ends the state. -/
def step (a : ℕ) (b : Bytes) : State → Step State × Process
  | .committed d => match ((h.row gid).bind (setNamed · b)).filter fun x => (gid, x) ∈ h.sets, (fileNamed b).bind (h.file a gid) with
    | some set, some F => (d.open φ h.proc account F set b).map (.map .opened) id
    | _, _ => (.stranger, h.proc)
  | .opened d => ((h.file a gid d.fd).elim (.ended .refused) fun F => (d.refine φ h.proc account F b).1.map .refined, h.proc)
  | .refined d => ((((h.row gid).bind (messageNamed · b)).filter fun x => (gid, x) ∈ h.messages).elim (.ended .refused) fun x =>
      (d.reveal φ h.proc account gid x.1 x.2 b).1.map .revealed, h.proc)
  | .revealed d => ((d.sign φ h.proc account b).1.map .flagged, h.proc)
  | .flagged d => (d.respond φ h.proc account b).map (.map .flagged) id
  | .ended => (.ended .refused, h.proc)
/-- A session keeps the set of an Open and the message of a Reveal that passed. -/
def note (step : ℕ) (b : Bytes) (s : Slot) : Slot := (h.row s.gid).elim s fun ρ =>
  if step = 2 then { s with set := (setNamed ρ b).getD 0 }
  else if step = 4 then { s with message := (messageNamed ρ b).map fun x => φ.H "filed" [x.1, x.2] } else s
/-- After a fault, keys, credits, accounts and sessions are gone, and no account or key comes in again. -/
def «end» : Host := { h with
  proc := .new (List.replicate 32 0) (List.replicate 32 0), limits.accounts := 0, callers := [], slots := [], ended := true }
/-- The step on the session at place i. A reply is stored with the next state, and a wait is not stored. -/
def advance (a i step now : ℕ) (b : Bytes) : Except Why Bytes × Host :=
  let s := h.slots[i]!; let r := h.step φ account s.gid a b s.state
  let put (s : Slot) : Host := { h with proc := r.2, slots := h.slots.set i s }
  match r.1 with
  | .next x reply =>
    (.ok reply, put { h.note φ step b s with state := x, touched := now, replies := s.replies ++ [(φ.H "filed" [b], reply)] })
  | .stranger => (.error .refused, put s)
  | .wait reply => (.ok reply, put s)
  | .ended w => (.error w, if w = .fault then h.end else put { s with state := .ended })
/-- A request over the bound on bytes is refused. A request that came before from this account gets the stored reply. Any other goes to Commit, where cm is the name of the key, or
to the first session of the account that has the handle cm and waits for the step. -/
def request (fresh : Bytes) (now : ℕ) (b : Bytes) : Except Why Bytes × Host :=
  match h.caller account, head b with
  | none, _ => (.error .refused, h)
  | _, none => (.error .malformed, h)
  | some a, some (step, cm) => if h.limits.bytes < b.length then (.error .malformed, h) else
    match ((h.slots.filter (·.account = account)).flatMap (·.replies)).lookup (φ.H "filed" [b]) with
    | some reply => (.ok reply, h)
    | none => if step = 1 then h.commit φ account cm a fresh now b else
      (h.slots.findIdx? fun s => s.cm = cm ∧ s.account = account ∧ s.state.waits = step).elim (.error .refused, h)
        fun i => h.advance φ account a i step now b
end Host
end Refine.RimeEarned
