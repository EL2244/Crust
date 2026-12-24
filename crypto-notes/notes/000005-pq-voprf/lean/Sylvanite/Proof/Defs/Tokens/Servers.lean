import Meta.Num
import Sylvanite.Spec.Tokens.Sha256
/-! What the issuer and the origin check (SPEC 11). -/
namespace Sylvanite.Tok

/-- Tagged types need a listed value and other types none. -/
def Allowed (k : Kind) (list : List Bytes) (ext : Bytes) : Prop := if k.tagged then ext ∈ list else ext = []

/-- The entry may answer the request now. -/
def Entry.Serves (e : Entry) (r : Request) (now : ℕ) : Prop :=
  e.kind = r.kind.value ∧ e.ValidAt now ∧ (sha256 e.key)[31]? = some r.truncated

/-- `i` names the first key that serves the request, if its extensions are allowed and there is one. -/
def Keyed (keys : List Entry) (allowed : List Bytes) (now : ℕ) (r : Request) : Option ℕ → Prop
  | some i => Allowed r.kind allowed r.ext ∧ (∃ e ∈ keys[i]?, e.Serves r now) ∧ ∀ e ∈ keys.take i, ¬ e.Serves r now
  | none => ¬ Allowed r.kind allowed r.ext ∨ ∀ e ∈ keys, ¬ e.Serves r now

/-- The tokens asked for by the requests that have a key. -/
def charge (l : List (Request × Option ℕ)) : ℕ := (l.map fun x => if x.2.isSome then x.1.kind.outputs else 0).sum

/-- The longest request of any type, with its header and extensions. -/
def longest : ℕ := (kinds.map fun k => 7 + k.maxRequest + if k.tagged then 256 else 0).foldr max 0

/-- Two keys clash if they are of one type, valid together, and have the same truncated id. -/
def Entry.Clash (a b : Entry) : Prop :=
  a.kind = b.kind ∧ (a.ValidAt b.nb ∨ b.ValidAt a.nb) ∧ (sha256 a.key)[31]? = (sha256 b.key)[31]?

structure Origin where
  kind : Kind
  (issuer info : Bytes)
  keys : List Entry
  exts : List Bytes
  period : ℕ
  /-- The keyed hash of the redemption contexts. -/
  tag : Bytes → Bytes

/-- What `origin_ok` accepts. -/
structure Origin.WF (o : Origin) : Prop where
  names : Challenge.WF ⟨o.kind.value, o.issuer, [], o.info⟩
  exts : ∀ x ∈ o.exts, IsExtensions x
  keys : ∀ e ∈ o.keys, e.WF
  once : Dir.repeats o.keys = false
  tag : ∀ m, (o.tag m).length = num(digestBytes)

/-- When the challenge of `back` periods ago stops being accepted. -/
def Origin.endAt (o : Origin) (now back : ℕ) : ℕ :=
  if o.period = 0 then 2 ^ 64 - 1 else min ((now / o.period - back + 2) * o.period) (2 ^ 64 - 1)

def Origin.challengeAt (o : Origin) (now back : ℕ) : Challenge :=
  let t := be 8 (o.endAt now back)
  ⟨o.kind.value, o.issuer, if o.period = 0 then [] else t ++ (o.tag (2 :: t)).take 24, o.info⟩

/-- The entry is of the origin's type, valid now, and has this id. -/
def Origin.Names (o : Origin) (e : Entry) (id : Bytes) (now : ℕ) : Prop :=
  e.kind = o.kind.value ∧ e.ValidAt now ∧ sha256 e.key = id

/-- The token passes every check but that of the authenticator, under key `i`, and its nonce is to be kept until
`expires`. -/
def Origin.Admits (o : Origin) (t : Token) (ext : Bytes) (now i expires : ℕ) : Prop :=
  t.kind = o.kind.value ∧ Allowed o.kind o.exts ext ∧ ∃ e ∈ o.keys[i]?, o.Names e t.keyId now ∧
    ∃ back ≤ 1, sha256 (o.challengeAt now back).enc = t.digest ∧ expires = min (o.endAt now back) e.na

end Sylvanite.Tok
