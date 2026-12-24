import Sylvanite.Proof.Defs.Tokens.Servers
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Spec.Code.Hashing
import Sylvanite.Gen.Tokens.T.Issuer
import Sylvanite.Gen.Tokens.T.Origin
/-! The terms in which the functions of issuer.rs and origin.rs are specified. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

abbrev listV (l : List (alloc.vec.Vec U8)) : List Bytes := l.map fun v => bytesV v.val

def keysV (l : List (Option Usize)) : List (Option ℕ) := l.map (Option.map (·.val))

/-- 0 for one token, 1 for an amortized batch; 2 is a generic batch. -/
def formOf (k : Kind) : ℕ := if 1 < k.outputs then 1 else 0

def requestMedia (form : ℕ) : Bytes := ascii <|
  if form = 0 then "application/private-token-request" else
  if form = 1 then "application/private-token-amortized-batch-request" else
  "application/private-token-generic-batch-request"

/-- What a plan guarantees. -/
structure Planned (keys : List Entry) (allowed : List Bytes) (form : ℕ) (body : Bytes) (now : ℕ)
    (p : issuer.Plan) : Prop where
  form_eq : p.form.val = form
  parsed : if form = 2 then IsBatch body (p.requests.val.map requestV) else
    ∃ r i, p.requests.val = [r] ∧ p.keys.val = [some i] ∧ (requestV r).WF ∧ body = (requestV r).enc ∧
      formOf (requestV r).kind = form
  keyed : List.Forall₂ (Keyed keys allowed now) (p.requests.val.map requestV) (keysV p.keys.val)
  charged : p.charge.val = charge ((p.requests.val.map requestV).zip (keysV p.keys.val))

/-- A malformed body gets 422, a single request under the wrong media type 415, and one without a key 422. -/
def Turned (keys : List Entry) (allowed : List Bytes) (form : ℕ) (body : Bytes) (now status : ℕ) : Prop :=
  if form = 2 then status = 422 ∧ ∀ rs, ¬ IsBatch body rs else
    (status = 422 ∧ ∀ r : Request, r.WF → body ≠ r.enc) ∨ ∃ r : Request, r.WF ∧ body = r.enc ∧
      if formOf r.kind = form then status = 422 ∧ Keyed keys allowed now r none else status = 415

/-- The response to send for a request: `none` if this machine failed, `some none` if the request is refused. -/
def sent (r : message.Request) (k : Option Usize) : issuer.Answer → Option (Option Bytes)
  | .Done b => if k.isNone then some none else
      if b.val.length = r.kind.response.val then some (some (bytesV b.val)) else none
  | .Refused => some none
  | .Broken => if k.isNone then some none else none

/-- The responses to send, if this machine did not fail. -/
def sentAll (p : issuer.Plan) (an : List issuer.Answer) : Option (List (Option Bytes)) :=
  ((p.requests.val.zip p.keys.val).zip an).mapM fun x => sent x.1.1 x.1.2 x.2

/-- 500 if this machine failed. A single request gets 200, or 422 with no body; a batch gets 200, 206 or 400 when
all, some or none of its requests are answered. -/
def replyOf (p : issuer.Plan) (an : List issuer.Answer) : ℕ × Bytes :=
  match sentAll p an with
  | none => (500, [])
  | some l =>
    if p.form.val = 2 then
      if ∀ x ∈ l, x = none then (400, []) else
        (if ∀ x ∈ l, x ≠ none then 200 else 206, encResponses ((p.requests.val.map (·.kind.value.val)).zip l))
    else l.head?.join.elim (422, []) (200, ·)

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

/-- The function of mac.rs over the hash function in use. -/
def keyed (key m : Bytes) : Bytes := (Hash.bytes (List.ofFn (hashFn (List.replicate 8 0 ++ key ++ m)))).take num(digestBytes)

def originV (o : origin.Origin) : Origin := ⟨kindV o.kind, bytesV o.issuer.val, bytesV o.origin_info.val,
  entriesV o.keys.val, listV o.extensions.val, o.period.val, keyed (bytesV o.secret.val)⟩

end Sylvanite.Impl.Tok
