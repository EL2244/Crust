import Sylvanite.Spec.Passwords.Common
/-!
Password hardening: the remote service, and the web server that is its client.
-/
namespace Sylvanite.Pw.Harden
open Final

variable {K St SK : Type} (shape : Bytes → Option Shape)

/-! ### The service, for one authenticated tenant -/

/-- A message: handle, key reference, and one or two requests. -/
def readMsg : Parser (Bytes × Bytes × List Bytes) := do
  pure (← take 32, ← field8, ← requests)

/-- The answer, if all requests are valid, the new cache entries and the new quota table. -/
def serve (keys : List (Key SK)) (seen : Bytes → Option Bytes) (rates : Rate × Rate) (tenant msg : Bytes)
    (now : ℕ) (full : Bool) (q : Quota) : Party K St SK (Option Bytes × List (Bytes × Bytes) × Quota) := do
  let (handle, kref, reqs) ← lift (readMsg.all msg)
  let t ← lift (tag "harden" tenant handle)
  evaluate shape keys seen t (reqs.map (kref, ·)) (spend rates t now full) q

/-! ### The web server -/

structure Record where
  (kref handle : Bytes)
  stretch : Stretch
  envelope : Bytes

def Record.read : Parser Record := do
  if (← num 1) ≠ 1 then throw .malformed
  pure ⟨← field8, ← take 32, ← Stretch.read, ← take num(64 + digestBytes)⟩

def Record.bytes (r : Record) : Except Err Bytes := do
  pure (1 :: (← put8 r.kref) ++ r.handle ++ r.stretch.bytes ++ r.envelope)

/-- The tenant, the service's current key and its older keys, the current costs, and a decoy secret. -/
structure Web (K : Type) where
  tenant : Bytes
  key : Key K
  older : List (Key K)
  stretch : Stretch
  decoy : Bytes

/-- A call in progress. -/
structure Waiting (St : Type) where
  (account x tag : Bytes)
  record : Record
  states : List (Pending St)

/-- What a correct password gives. `stale` holds the input if the record uses an old key or old costs. -/
structure Opened where
  (secret account handle : Bytes)
  stale : Option Bytes

variable (w : Web K)

def Web.blank (handle : Bytes) : Record := ⟨w.key.1, handle, w.stretch, List.replicate num(64 + digestBytes) 0⟩

/-- The message with `n` requests for `x` under the record's key and handle. -/
def start (account x : Bytes) (r : Record) (n : ℕ) : Party K St SK (Bytes × Waiting St) := do
  let k ← need .unknownKey ((w.key :: w.older).lookup r.kref)
  let t ← lift (tag "harden" w.tenant r.handle)
  let kref ← lift (put8 r.kref)
  let asks ← (List.replicate n ()).mapM fun _ => ask shape (r.kref, k) t x
  pure (r.handle ++ kref ++ (asks.map Prod.fst).flatten, ⟨account, x, t, r, asks.map Prod.snd⟩)

/-- Sets a password under a new handle. `keep` is a 32-byte data key to keep. -/
def enrol (account pw : Bytes) (keep : Option Bytes) : Party K St SK (Bytes × Waiting St × Bytes) := do
  let secret ← keep.elim (rand 32) pure
  let r := w.blank (← rand 32)
  let n ← enrolment shape r.kref
  let (m, p) ← start shape w account (← input pw) r n
  pure (m, p, secret)

/-- Moves a stale record that has just opened to the current key and costs, under the same handle. -/
def rekey (o : Opened) : Party K St SK (Bytes × Waiting St × Bytes) := do
  let r := w.blank o.handle
  let n ← enrolment shape r.kref
  let (m, p) ← start shape w o.account (← need .malformed o.stale) r n
  pure (m, p, o.secret)

/-- Checks a password against a record, or against a decoy if there is none. Also says whether the record
is stale. -/
def verify (account pw : Bytes) (record : Option Bytes) : Party K St SK (Bytes × Waiting St × Bool) := do
  let decoy := w.blank (← hash 32 "decoy handle" [w.decoy, account])
  let r ← record.elim (pure decoy) fun b => lift (Record.read.all b)
  let (m, p) ← start shape w account (← input pw) r 1
  pure (m, p, decide (r.kref ≠ w.key.1 ∨ r.stretch ≠ w.stretch))

def Waiting.rw (p : Waiting St) (resp : Bytes) : Party K St SK Bytes := do
  Pw.rw p.record.stretch p.record.kref p.tag p.x (← agree p.states resp)

/-- The record to store. -/
def enrolled (p : Waiting St) (secret resp : Bytes) : Party K St SK Bytes := do
  let e ← enclose (← p.rw resp) [str "harden", p.account] secret
  lift { p.record with envelope := e }.bytes

def verified (p : Waiting St) (stale : Bool) (resp : Bytes) : Party K St SK Opened := do
  let secret ← disclose (← p.rw resp) [str "harden", p.account] p.record.envelope
  pure ⟨secret, p.account, p.record.handle, if stale then some p.x else none⟩

end Sylvanite.Pw.Harden
