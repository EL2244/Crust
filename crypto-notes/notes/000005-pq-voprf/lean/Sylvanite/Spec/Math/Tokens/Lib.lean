import Sylvanite.Spec.Math.Tokens.System
import Sylvanite.Spec.Math.Tokens.Record
import Sylvanite.Spec.Math.Tokens.AuthModel
import Sylvanite.Spec.Tokens.Sha256
/-!
The machine on byte strings: the functions that it calls, its actions and events, and the conditions `ConfigOk` on a
configuration.
-/
namespace Sylvanite.Tok.Client

def offerOf (o : Tok.Offer) : Offer := ⟨o.challenge, o.tokenKey, o.ext⟩

def media (form : ℕ) : Bytes := ascii <|
  if form = 0 then "application/private-token-response" else
  if form = 1 then "application/private-token-amortized-batch-response" else
  "application/private-token-generic-batch-response"

def orElse {α} (e : Err) (x : Option α) : Except Err α := x.elim (.error e) .ok

open Classical in
/-- `pd` gives the parameter digest of a type. -/
@[reducible] noncomputable def lib (pd : ℕ → Bytes) : Lib where
  Cons := Dir.Consistent
  consUri c := c.listed.uri
  current := Dir.current
  list t w now := if t.length < 8 then .error .malformed else if min (beVal (t.take 8) + w) top < now then .error .directory else
    (readDirectory (t.drop 8)).elim (.error .malformed) fun d => orElse .directory (Dir.shipped d w)
  readOffers f := (readOffers f).map offerOf
  readTimes := Rec.readTimes
  writeTimes := Rec.encTimes
  sha := sha256
  bare := bare
  allows a b := decide (AllowsOrigin a b)
  entryOk := Dir.entryOk
  keyPath := Dir.keyPath hex
  params := pd
  split b k n := orElse .malformed (readResponses (List.replicate n k) b)
  respMedia := media

def Inp.token (x : Inp Bytes) (auth : Bytes) : Token := ⟨x.kind, x.nonce, x.digest, x.keyId, auth⟩
def Inp.bytes (x : Inp Bytes) : Bytes := (x.token []).input
def Cred.pair (x : Cred Bytes Bytes) : Token × Bytes := (x.inp.token x.auth, x.ext)
def Cred.row (x : Cred Bytes Bytes) : Token × Bytes × ℕ := (x.inp.token x.auth, x.ext, x.ends)
def credOf (x : Token × Bytes × ℕ) : Cred Bytes Bytes :=
  ⟨⟨x.1.kind, x.1.nonce, x.1.digest, x.1.keyId⟩, x.1.auth, x.2.1, x.2.2⟩
def Cred.header (x : Cred Bytes Bytes) : Bytes := headerOf x.pair.1 x.ext
def Wallet.bytes (w : Wallet Bytes Bytes) : Bytes := Rec.encWallet (w.version, w.held.map Cred.row)
def decWallet (b : Bytes) : Option (Wallet Bytes Bytes) := (Rec.readWallet b).map fun w => ⟨w.1, w.2.map credOf⟩

/-- The actions and events of machine.rs. -/
inductive BAction
  | read (r : ℕ)
  | swap (r : ℕ) (old new : Bytes)
  | list
  | get (url : Bytes) (limit : ℕ)
  | post (url : Bytes) (form : ℕ) (body : Bytes) (limit : ℕ)
  | random (n : ℕ)
  | seal (text : Bytes)
  | check (text tag : Bytes)
  | validate (key pk : Bytes)
  | load (key short : Bytes)
  | blind (xs : List Bytes) (tag : Bytes)
  | finalize (resp : Bytes)
  | header (h : Bytes)
  | count (n : ℕ)
  | fail (e : Err)

inductive BEvent
  | bytes (b : Bytes)
  | flag (b : Bool)
  | reply (status : ℕ) (media body : Bytes)
  | outputs (l : List Bytes)
  | failed (e : Err)

def Action.bytes : Action Bytes Bytes Bytes → BAction
  | .read r => .read r
  | .swap r o n => .swap r o n
  | .readW => .read 2
  | .swapW o w => .swap 2 o w.bytes
  | .list => .list
  | .get u l => .get u l
  | .post u f b l => .post u f b l
  | .random n => .random (32 * n)
  | .seal t => .seal t
  | .check t u => .check t u
  | .validate k p => .validate k p
  | .load k s => .load k s
  | .blind xs t => .blind (xs.map Inp.bytes) t
  | .finalize r => .finalize r
  | .header x => .header x.header
  | .count n => .count n
  | .fail e => .fail e

def chunks (b : Bytes) : List Bytes := (List.range (b.length / 32)).map fun i => (b.drop (32 * i)).take 32

def BEvent.plain : BEvent → Event Bytes Bytes Bytes
  | .bytes b => .bytes b
  | .flag b => .flag b
  | .reply s m b => .reply s m b
  | .outputs l => .outputs l
  | .failed e => .failed e

def BEvent.wallet : BEvent → Event Bytes Bytes Bytes
  | .bytes b => if b.length ≤ maxRecord then .wallet b (decWallet b) else .failed .malformed
  | ev => ev.plain

def BEvent.nonces : BEvent → Event Bytes Bytes Bytes
  | .bytes b => if b.length % 32 = 0 then .nonces (chunks b) else .failed .malformed
  | ev => ev.plain

/-- How the position reads an event. -/
def BEvent.typed {L : Lib} : At L Bytes Bytes → BEvent → Event Bytes Bytes Bytes
  | .takeRead .., ev | .addRead .., ev | .forgetRead, ev => ev.wallet
  | .nonces .., ev => ev.nonces
  | _, ev => ev.plain

variable {pd : ℕ → Bytes}

structure ConfigOk (c : Config (lib pd)) : Prop where
  kind : c.kind ∈ kinds
  issuer : c.issuer.length ≤ 65535
  base : c.base.length ≤ 65535
  requestUrl : c.requestUrl.length ≤ 65535
  keyBase : c.keyBase.length ≤ 65535
  batch : 1 ≤ c.batch ∧ c.batch ≤ 16
  failures : c.failures ≤ 1024
  cells : c.cells.length ≤ 16 ∧ ∀ x ∈ c.cells, x.info.length ≤ 65535 ∧ if c.kind.tagged then IsExtensions x.ext else x.ext = []
  distinct : c.cells.Nodup
  period : 0 < c.period
  hasBase : c.base ≠ []

end Sylvanite.Tok.Client
