import Meta.Num
import Sylvanite.Spec.Hash
/-! The messages of the Privacy Pass layer (SPEC 11; RFC 9577, RFC 9578 and the drafts), as encodings. -/
namespace Sylvanite.Tok

abbrev Bytes := List Byte

/-- `x` in `n` bytes, most significant first. -/
def be (n x : ℕ) : Bytes := (List.range n).reverse.map fun i => BitVec.ofNat 8 (x / 256 ^ i)

def vec16 (b : Bytes) : Bytes := be 2 b.length ++ b

/-- The shortest variable-size integer of RFC 9000, section 16. -/
def varint (n : ℕ) : Bytes :=
  if n < 2 ^ 6 then be 1 n else if n < 2 ^ 14 then be 2 (2 ^ 14 + n) else
  if n < 2 ^ 30 then be 4 (2 ^ 31 + n) else be 8 (3 * 2 ^ 62 + n)

def vecVar (b : Bytes) : Bytes := varint b.length ++ b

def ascii (s : String) : Bytes := s.toList.map fun c => BitVec.ofNat 8 c.toNat

/-- A token type; lengths in bytes. -/
structure Kind where
  value : ℕ
  outputs : ℕ
  tagged : Bool
  (keyLen maxPublicKey minRequest maxRequest response : ℕ)
  deriving DecidableEq

def kinds : List Kind :=
  [⟨0x5303, 1, false, num(digestBytes + 1), num(maxKeyV192), num(minReqV192), num(maxReqV192), num(fpBytes + digestBytes)⟩, ⟨0x5304, 1, true, num(digestBytes + 1), num(maxKeyV192T), num(minReqV192T), num(maxReqV192T), num(fpBytes + digestBytes)⟩,
   ⟨0x5305, 31, false, num(digestBytes + 1), num(maxKeyB192), num(minReqB192), num(maxReqB192), num(31 * fpBytes + digestBytes)⟩]

def kind (value : ℕ) : Option Kind := kinds.find? (·.value = value)

/-- An Extensions structure: (type, data) pairs in ascending order of type, at most 256 bytes in all. -/
def IsExtensions (b : Bytes) : Prop :=
  ∃ l : List (ℕ × Bytes), (∀ x ∈ l, x.1 < 2 ^ 16) ∧ (l.map Prod.fst).Pairwise (· ≤ ·) ∧
    b = vec16 (l.flatMap fun x => be 2 x.1 ++ vec16 x.2) ∧ b.length ≤ 256

/-- The empty string stands for no extensions. -/
def Kind.Fits (k : Kind) (ext : Bytes) : Prop := if k.tagged then IsExtensions ext else ext = []

/-- A host name with an optional port. -/
def IsName (s : Bytes) : Prop :=
  s ≠ [] ∧ ∀ c ∈ s, c ∈ ascii "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._:[]"

/-- The parts between commas. -/
def names (s : Bytes) : List Bytes := s.splitOn 44

structure Challenge where
  kind : ℕ
  (issuer context info : Bytes)
  deriving DecidableEq

def Challenge.WF (c : Challenge) : Prop :=
  c.kind < 2 ^ 16 ∧ IsName c.issuer ∧ c.issuer.length < 2 ^ 16 ∧ (c.context.length = 0 ∨ c.context.length = 32) ∧
    (c.info = [] ∨ ∀ s ∈ names c.info, IsName s) ∧ c.info.length < 2 ^ 16

def Challenge.enc (c : Challenge) : Bytes :=
  be 2 c.kind ++ vec16 c.issuer ++ be 1 c.context.length ++ c.context ++ vec16 c.info

structure Token where
  kind : ℕ
  (nonce digest keyId auth : Bytes)
  deriving DecidableEq

def Token.WF (t : Token) : Prop :=
  t.kind < 2 ^ 16 ∧ t.nonce.length = 32 ∧ t.digest.length = 32 ∧ t.keyId.length = 32 ∧ t.auth.length = num(digestBytes)

/-- The input of the OPRF. -/
def Token.input (t : Token) : Bytes := be 2 t.kind ++ t.nonce ++ t.digest ++ t.keyId

def Token.enc (t : Token) : Bytes := t.input ++ t.auth

structure Request where
  kind : Kind
  truncated : Byte
  (blinded ext : Bytes)

def Request.WF (r : Request) : Prop :=
  r.kind ∈ kinds ∧ r.kind.minRequest ≤ r.blinded.length ∧ r.blinded.length ≤ r.kind.maxRequest ∧ r.kind.Fits r.ext

def Request.enc (r : Request) : Bytes := be 2 r.kind.value ++ [r.truncated] ++ vecVar r.blinded ++ r.ext

/-- A generic batch of encoded requests. -/
def encRequests (rs : List Bytes) : Bytes := vecVar rs.flatten

/-- A generic batch of responses, each with its type; `none` where the issuer refused. -/
def encResponses (rs : List (ℕ × Option Bytes)) : Bytes :=
  vecVar (rs.flatMap fun r => r.2.elim [0] fun b => 1 :: be 2 r.1 ++ b)

/-- A directory entry: the key is in use from `nb` until just before `na`. -/
structure Entry where
  kind : ℕ
  key : Bytes
  (nb na : ℕ)
  deriving DecidableEq

def Entry.ValidAt (e : Entry) (now : ℕ) : Prop := e.nb ≤ now ∧ now < e.na

instance (e : Entry) (now : ℕ) : Decidable (e.ValidAt now) := inferInstanceAs (Decidable (_ ∧ _))

/-- A known type, a key of its length that starts with its suite id, and a window that is not empty. -/
def Entry.WF (e : Entry) : Prop :=
  (∃ k, Tok.kind e.kind = some k ∧ e.key.length = k.keyLen) ∧ e.key.head? = some (BitVec.ofNat 8 (e.kind % 16)) ∧
    e.nb < e.na ∧ e.na < 2 ^ 64

structure Directory where
  uri : Bytes
  keys : List Entry
  deriving DecidableEq

/-- The body of a generic batch of at most 16 requests. -/
def IsBatch (b : Bytes) (rs : List Request) : Prop :=
  rs.length ≤ 16 ∧ (∀ r ∈ rs, r.WF) ∧ b = encRequests (rs.map Request.enc)

namespace Dir
def clash (gap : ℕ) (a b : Entry) : Bool := a.key = b.key || (a.kind = b.kind && a.nb < b.nb + gap && b.nb < a.nb + gap)

/-- No two entries clash. -/
def Apart (gap : ℕ) (keys : List Entry) : Prop := keys.Pairwise fun a b => clash gap a b = false
instance (gap keys) : Decidable (Apart gap keys) := inferInstanceAs (Decidable (List.Pairwise _ _))

/-- Some key occurs twice. -/
def repeats (keys : List Entry) : Bool := !decide (Apart 0 keys)
end Dir

end Sylvanite.Tok
