import Common.Hardness
/-! # Lists of votes: formats and checks

What a vote key signs, when a list of signatures passes, what counts as evidence, and how headers link. Everything in
this file is a function of public bytes. -/
namespace Consensus
open Common

abbrev U64 := Fin (2 ^ 64)
/-- A digest has 48 bytes. -/
abbrev Digest := List.Vector (Fin 256) 48

/-- The two primitives: a hash function with a label for each use, and a signature scheme on bytes. Both are fixed
functions, and no random oracle is assumed. A signer may give up. -/
structure Suite where
  hash : (label data : Bytes) → Digest
  keyLen : ℕ
  keygen : PMF (Bytes × Bytes)
  sign : (sk msg : Bytes) → PMF (Option Bytes)
  verify : (pk msg sig : Bytes) → Bool

def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- The number n in k bytes, the most significant first. -/
def be : (k n : ℕ) → Bytes
  | 0, _ => []
  | k + 1, n => be k (n / 256) ++ [.ofNat 256 n]

/-! ## Committees, headers and terms -/

/-- The number f of faulty members that a committee of n members bears, and its quorum n - f. -/
def faults (n : ℕ) : ℕ := (n - 1) / 3
def quorum (n : ℕ) : ℕ := n - faults n

/-- One member of a committee: an identity and the vote key that it lists. -/
structure Member where
  (id : Digest) (key : Bytes)
  deriving DecidableEq
abbrev Committee := List Member
def Committee.input (K : Committee) : Bytes := be 2 K.length ++ K.flatMap fun m => m.id.1 ++ m.key

/-- A header names its parent, the domain under which it is voted, the next committee (all zero if none) and its body. -/
structure Header where
  (height : U64) (parent domain next body : Digest)
  deriving DecidableEq
def Header.input (h : Header) : Bytes := be 8 h.height ++ h.parent.1 ++ h.domain.1 ++ h.next.1 ++ h.body.1
/-- A turn is a header that names a next committee. -/
def Header.IsTurn (h : Header) : Prop := h.next ≠ .replicate 48 0

/-- A term: a committee with the header that seated it. -/
structure Term where
  (turn : Header) (seats : Committee)
  deriving DecidableEq
abbrev Term.size (T : Term) : ℕ := T.seats.length

variable (S : Suite)
def digest (h : Header) : Digest := S.hash (ascii "simplex-lists/header") h.input
def Committee.digest (K : Committee) : Digest := S.hash (ascii "simplex-lists/committee") K.input
/-- The domain of a term is the digest of the header that seated its committee. -/
def Term.domain (T : Term) : Digest := digest S T.turn
/-- The header names this committee, which has 1 to 1,024 members with distinct identities. Keys may repeat, and the
premises count members by the keys that they list. -/
def Term.Fits (T : Term) : Prop :=
  T.turn.IsTurn ∧ T.turn.next = T.seats.digest S ∧ 1 ≤ T.size ∧ T.size ≤ 1024 ∧
    (T.seats.map (·.id)).Nodup ∧ ∀ m ∈ T.seats, m.key.length = S.keyLen

/-! ## What a vote key signs -/

/-- A block, named by its digest, in a view of an epoch, on the block notarized in an earlier view. -/
structure Proposal where
  (epoch view parent : U64) (payload : Bytes)
  deriving DecidableEq
/-- The three votes of Simplex, and the statement that a header is final. -/
inductive Subject
  | notarize (p : Proposal) | nullify (epoch view : U64) | finalize (p : Proposal) | attest (height : U64) (header : Bytes)
  deriving DecidableEq
def Subject.body : Subject → Bytes
  | notarize p => 0 :: be 8 p.epoch ++ be 8 p.view ++ be 8 p.parent ++ p.payload
  | nullify e v => 1 :: be 8 e ++ be 8 v
  | finalize p => 2 :: be 8 p.epoch ++ be 8 p.view ++ be 8 p.parent ++ p.payload
  | attest n d => 3 :: be 8 n ++ d
/-- The message of member j in term T: a constant prefix, the domain, the index of the member and the body, formatted as
FIPS 204 formats a message under the empty context string (Algorithm 2, line 10). Other uses of a vote key, such as the
post of a next key, have bodies of other kinds. -/
def message (T : Term) (j : ℕ) (s : Subject) : Bytes := 0 :: 0 :: (ascii "simplex-lists" ++ (T.domain S).1 ++ be 4 j ++ s.body)
/-- The shape of a vote's or an attestation's message, read from its bytes: the format bytes, the prefix, and a kind of
0 to 3 after the domain and the index. An honest key signs nothing else of this shape. -/
def VoteShaped (m : Bytes) : Prop := m.take 15 = 0 :: 0 :: ascii "simplex-lists" ∧ ∃ k, m[67]? = some k ∧ k.val ≤ 3
/-- The signature verifies under the key of member j. -/
def Signs (T : Term) (j : ℕ) (s : Subject) (sig : Bytes) : Prop :=
  ∃ m, T.seats[j]? = some m ∧ S.verify m.key (message S T j s) sig

/-! ## Lists and evidence -/

/-- A list: members, by their places in the committee, with their signatures. -/
abbrev Cert := List (ℕ × Bytes)
/-- The places ascend strictly, so that no member counts twice, and each signature verifies. -/
def Passes (T : Term) (s : Subject) (c : Cert) : Prop :=
  c.Pairwise (·.1 < ·.1) ∧ ∀ x ∈ c, Signs S T x.1 s x.2
/-- Two votes that no honest validator casts both, in one view of the epoch e: notarize votes on two proposals,
finalize votes on two proposals, or a nullify vote and a finalize vote. -/
def Conflict (e : U64) : Subject → Subject → Prop
  | .notarize p, .notarize r | .finalize p, .finalize r => p.epoch = e ∧ r.epoch = e ∧ p.view = r.view ∧ p ≠ r
  | .nullify e' v, .finalize p | .finalize p, .nullify e' v => e' = e ∧ p.epoch = e ∧ p.view = v
  | _, _ => False
/-- Evidence against member j: two conflicting votes that verify under its key. -/
def Evidence (T : Term) (j : ℕ) (s : Subject) (sig : Bytes) (s' : Subject) (sig' : Bytes) : Prop :=
  (∃ e, Conflict e s s') ∧ Signs S T j s sig ∧ Signs S T j s' sig'

/-! ## Epochs and links -/

/-- An epoch holds L heights. -/
def epochOf (L height : ℕ) : ℕ := height / L
def IsLast (L height : ℕ) : Prop := height % L = L - 1
/-- The header x stands on y: it is one higher, names y as its parent, and is a turn only at the end of an epoch. -/
def Follows (L : ℕ) (y x : Header) : Prop :=
  (x.height : ℕ) = y.height + 1 ∧ x.parent = digest S y ∧ (x.IsTurn → IsLast L x.height)

end Consensus
