import Sylvanite.Spec.Tokens.Base64
/-! The header fields of RFC 9577 and the directory of RFC 9578, as this layer writes them. -/
namespace Sylvanite.Tok

/-- `, name="value"`. -/
def paramText (name : String) (value : Bytes) : Bytes := ascii ", " ++ ascii name ++ ascii "=\"" ++ value ++ ascii "\""

def extText (ext : Bytes) : Bytes := if ext = [] then [] else paramText "extensions" (b64 ext)

/-- The value of the Authorization field. -/
def headerOf (t : Token) (ext : Bytes) : Bytes :=
  ascii "PrivateToken token=\"" ++ b64 t.enc ++ ascii "\"" ++ extText ext

/-- A challenge with its parameters. -/
structure Offer where
  challenge : Challenge
  tokenKey : Option Bytes
  maxAge : Option ℕ
  ext : Bytes

/-- The value of the WWW-Authenticate field. -/
def Offer.text (o : Offer) : Bytes :=
  ascii "PrivateToken challenge=\"" ++ b64 o.challenge.enc ++ ascii "\"" ++
    (o.tokenKey.elim [] fun k => paramText "token-key" (b64 k)) ++
    (o.maxAge.elim [] fun a => paramText "max-age" (decimal a)) ++ extText o.ext

/-- Extensions are absent, or well formed and given for a type that takes them. -/
def ExtOk (value : ℕ) (ext : Bytes) : Prop :=
  ext = [] ∨ (IsExtensions ext ∧ ∃ k, kind value = some k ∧ k.tagged = true)

def Offer.WF (o : Offer) : Prop := o.challenge.WF ∧ (∀ a ∈ o.maxAge, a < 2 ^ 64) ∧ ExtOk o.challenge.kind o.ext

/-- A backslash before each quote and backslash. -/
def escape (s : Bytes) : Bytes := s.flatMap fun c => if c = 34 ∨ c = 92 then [92, c] else [c]

def Entry.json (e : Entry) : Bytes :=
  ascii "{\"not-after\":" ++ decimal e.na ++ ascii ",\"not-before\":" ++ decimal e.nb ++
    ascii ",\"token-key\":\"" ++ b64 e.key ++ ascii "\",\"token-type\":" ++ decimal e.kind ++ ascii "}"

def Directory.json (d : Directory) : Bytes :=
  ascii "{\"issuer-request-uri\":\"" ++ escape d.uri ++ ascii "\",\"token-keys\":[" ++
    (ascii ",").intercalate (d.keys.map Entry.json) ++ ascii "]}"

/-- What a directory that is read satisfies: a printable URI, and at most 1024 well-formed entries. -/
def Directory.WF (d : Directory) : Prop :=
  (∀ c ∈ d.uri, 32 < c.toNat ∧ c.toNat < 127) ∧ d.keys.length ≤ 1024 ∧ ∀ e ∈ d.keys, e.WF

end Sylvanite.Tok
