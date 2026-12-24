import Refine.NunatakCores.Statement.Party
/-! # Runs of a holder

The steps of memory in any order, from a new party on, with a log of what happens. The last digests of its passes differ, which fails at a
collision of the oracle, if the input of a salt repeats (fresh bytes after another draw or a new start, and in the sealed form print and count with them), or if a party is copied or restored.
A pass tests its digest only against the names that memory and the request still hold (New), so this premise stays for names that have left. The claims speak of names, not of values. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Common (Bytes)

/-- A pass with its last digest, signers and approvers; MACs of approvers that pass; a step with the digest of its message and its bytes;
a reply that passes the tests and Check; and an item that a step opens. -/
inductive Event
  | made (g : Bytes) (signers approvers : ℕ)
  | approved (g : Bytes) (approvers : ℕ) (h : Bytes)
  | sent (key : Ident) (step : ℕ) (h bytes : Bytes)
  | passed (key : Ident) (step : ℕ) (h : Bytes)
  | opened (item : Ident)
def Event.bytes : Event → Bytes
  | .sent _ _ _ x => x
  | _ => []
/-- The events of an entry that is not refused and sends more. -/
def events (P : Party) (A : Approval) (m : Memory Flying) (b more : Bytes) : List Event := (Signer.target m b).elim [] fun a =>
  let (kind, h, s, n) := ((b.getD 0 0).val, bytes A.message.val, P.share.group.profile.stages.val, a.flight.elim 0 (·.sent + 1))
  if kind = 0 ∨ kind = 2 then .sent a.key n h more :: if n = 0 ∨ n = s + 2 then [] else [.opened a.names[n % (s + 1)]!]
  else if kind = 1 ∧ ∃ f ∈ a.flight, ∃ f', f.message = h ∧ Signer.Takes P f (b.drop 10) f' then [.passed a.key (n - 1) h]
  else if kind = 4 ∧ Signer.Macs P A a (b.drop 10) then [.approved a.key.1 a.approvers h] else []
/-- The events of at most n entries, newest first, up to the first refusal. -/
def logOf (P : Party) (A : Approval) : ℕ → Memory Flying → Bytes → List Event
  | n + 1, m, y :: b => match Signer.entry P A m (y :: b) with
    | some (.ok (len, more), m') => logOf P A n m' ((y :: b).drop (10 + len)) ++ events P A m (y :: b) more
    | _ => []
  | _, _, _ => []
def Memory.withdrawn {φ : Type} (m : Memory φ) : Memory φ := { m with attempts := m.attempts.map fun a => { a with approved := none } }

/-- Memory and the log, newest event first. Drops, locks, Fail, Close and refusals shrink memory (SpentOnce, Once). -/
inductive Run (p : Profile) : Memory Flying → List Event → Prop
  | new : Run p ⟨[], []⟩ []
  | entry {m log} P A b len more m' : Run p m log → P.share.group.profile = p → Signer.entry P A m b = some (.ok (len, more), m') →
      Run p m' (events P A m b more ++ log)
  | shrink {m log} m' : Run p m log → m.Shrinks m' → Run p m' log
  | withdraw {m log} : Run p m log → Run p m.withdrawn log
  | pass {m log} o (made : items.Made) : Run p m log → Ordered p o → (made.items.val.map (·.1)).Nodup →
      (∀ S R, .made (bytes made.digest.val) S R ∉ log) →
      Run p (m.pass o made) (.made (bytes made.digest.val) o.signers.val o.approvers.val :: log)

/-- What the earlier events l hold. -/
def Event.After (p : Profile) (l : List Event) : Event → Prop
  | .sent key n h _ => n ≤ p.stages.val + 2 ∧ (∀ n' h' x, .sent key n' h' x ∈ l → n' < n ∧ h' = h) ∧ (∀ j < n, .passed key j h ∈ l) ∧
      ∃ S R, .made key.1 S R ∈ l ∧ Approve p S R ∧ (R ≠ 0 → .approved key.1 R h ∈ l)
  | .passed key n h => ∃ x, .sent key n h x ∈ l
  | .opened x => .opened x ∉ l
  | _ => True

/-- **In each run**, an attempt sends each step at most once, in rising order and on one message. A step follows the replies to all earlier
steps, each of which has passed its tests, so the release follows the top, all blocks, the nonce and Check. All steps follow the MACs of
the approvers on this message, if the profile has approvers. No item is opened twice. -/
def InOrder : Prop := ∀ p m log, Run p m log → ∀ later e earlier, log = later ++ e :: earlier → e.After p earlier

/-- **The calls of a holder are steps of a run.** A list of entries logs the events of these entries, which hold all bytes that it sends. The other calls change memory as Joins,
Rounds and Signing say. -/
def Logged : Prop := ∀ (P : Party) log, let p := P.share.group.profile
  Run p (memory flying P.pool) log →
  (∀ A b x m', Signer.signs P A b = some (x, m') →
    let new := if Signer.Under P A then logOf P A 256 (memory flying P.pool) b else []
    Run p m' (new ++ log) ∧ ∀ out, x = .ok out → out = new.reverse.flatMap Event.bytes) ∧
  ∀ pl : pool.Pool, let (m, m') := (memory id P.pool, memory id pl)
    (m.Shrinks m' ∨ m' = m.withdrawn.closeFlights → Run p (memory flying pl) log) ∧
    ∀ o (made : items.Made), Ordered p o → (made.items.val.map (·.1)).Nodup → (∀ S R, .made (bytes made.digest.val) S R ∉ log) →
      m' = m.pass o made → Run p (memory flying pl) (.made (bytes made.digest.val) o.signers.val o.approvers.val :: log)

/-- **A reply that fails its tests closes the attempt, and a false Check drops all items and attempts.** A reply that is refused closes all
flights, by Signer.entries and Leaves. -/
def Stops : Prop := ∀ (P : Party) (m : Memory Flying) i f b s passes, m.Apart → ∀ a ∈ m.attempts[i]?,
  let p := P.share.group.profile
  let common := replyBytes p f.sent
  take p (tOf P.share.group) f.view f.sent (b.take common) = .ok (s, passes) →
  (passes = false → ∀ x, (Signer.reply P m i f b).1 = .ok x → a.key ∉ (Signer.reply P m i f b).2.keys) ∧
  ∀ x, p.stages.val < f.sent → common + 64 ≤ b.length → unpackQ 11 ((b.drop common).take 32) = some x →
    ¬ Check P.share s f.own (fOf x, kOf ((b.drop (common + 32)).take 32)) → Signer.reply P m i f b = (.error .Test, ⟨[], []⟩)

end Refine.NunatakCores
