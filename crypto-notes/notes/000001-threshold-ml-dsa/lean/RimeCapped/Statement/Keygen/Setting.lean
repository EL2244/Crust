import Rime.Model.Protocol
/-! # Key generation on messages: the setting and the inputs of the hash

Keys come from Rime's key generation (specs/rime.md, section 5) with the changes of section 6 of specs/rime-capped.md. These files restate
Rime/Model/Protocol.lean with those changes. They hold for any number n of parties, any threshold t and any signing form, and
Statement/Keygen/Signer fixes n = t = T and the session of Statement/Game.

The byte types and the three primitives are Rime's: the identity scheme (ML-DSA-87), the key encapsulation (ML-KEM-1024) and the keyed function F
(KMACXOF256). They are arbitrary fixed functions, and the bound pays for them by terms. The hashes of key generation (HK, which all forms share, and HR) are one
random oracle with a constructor for each tag. ExpandA is one random function of ρ. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common
export Rime (B Dig Seed Key Block Strings xor Wide Wide.xor Wide.of Wide.read Scheme Kem B.bytes xorBytes Box flat keys context format pointOf Step)

/-- The keyed function F: a 32-byte key, a purpose, a counter and a 64-byte label give 136 bytes. -/
abbrev Prf := Rime.Prf
/-- The strings of one key check: three blocks for each sample, for up to 2^30 samples. -/
abbrev Tape := Fin (2 ^ 30) → Fin 3 → Block
/-- The uses of F under one key: key identifiers, pieces, tokens of sessions and key checks. No two uses read one block. -/
inductive Use | id (ctr : ℕ) (lab : Dig) | piece (lab : Dig) | token (lab : Dig) | check (lab : Dig)
abbrev Use.Ans : Use → Type | id .. | token _ => Dig | piece _ => Strings | check _ => Tape
/-- The purposes are ID = 1, PIECE = 7, TOKEN = 15 and CHECK = 16. -/
def Prf.use (F : Prf) (K : Key) : (u : Use) → u.Ans
  | .id c lab => (F K 1 c lab).cut 0 64
  | .piece lab => fun i => F K 7 i lab
  | .token lab => (F K 15 0 lab).cut 0 64
  | .check lab => fun s k => F K 16 (3 * s + k) lab

/-- The corrupt set C, so corruption is static, an honest party h, the three primitives, and caps on the runs of h and on the runs in all. -/
structure World (n : ℕ) where (C : Finset (Fin n)) (h : Fin n) (identity : Scheme) (kem : Kem) (prf : Prf) (qG qRun : ℕ)
/-- A row as key generation reads it: the number of parties, the threshold, whether parties share pair keys, the sampler of a piece, the key part of a
piece, the samples that a key check reads from its strings, the check on a piece and these samples, and the world. -/
structure Setting where
  (n t : ℕ) (pairs : Bool) (draw : Strings → Option Pair) (part : Pair → Pair) (Samples : Type) (samples : Tape → Samples)
  (check : Pair → Samples → Prop) (W : World n)
variable {G : Setting} {α : Type}
/-- The listed image of a piece is that of its key part. -/
def Setting.image (G : Setting) (A : Mat) (x : Pair) : Vec 6 Fq := Common.image A (G.part x)
/-- A party, numbered from 0 here and from 1 in the specification. -/
abbrev Party (G : Setting) := Fin G.n
def number (i : Party G) : ℕ := i + 1
/-- A set U of t - 1 parties. It indexes the piece that the parties outside U hold. -/
abbrev PieceSet (G : Setting) := {C : Finset (Party G) // #C = G.t - 1}
def Honest (i : Party G) : Prop := i ∉ G.W.C
def pieceSets (G : Setting) : List (PieceSet G) := (List.range (2 ^ G.n)).filterMap fun m =>
  let C := univ.filter fun i : Party G => m.testBit i; if h : #C = G.t - 1 then some ⟨C, h⟩ else none
/-- The dealer of a piece: the least party that holds it. -/
def dealer (C : PieceSet G) : Option (Party G) := (List.finRange G.n).find? (· ∉ C.1)
def dealtBy (i : Party G) : List (PieceSet G) := (pieceSets G).filter (dealer · = some i)
/-- The pieces that a party holds, and those that i sends to j. -/
def held (i : Party G) : List (PieceSet G) := (pieceSets G).filter (i ∉ ·.1)
def sent (i j : Party G) : List (PieceSet G) := (dealtBy i).filter (j ∉ ·.1)
def above (i : Party G) : List (Party G) := (List.finRange G.n).filter (i < ·)
def below (i : Party G) : List (Party G) := (List.finRange G.n).filter (· < i)
def others (i : Party G) : List (Party G) := (List.finRange G.n).filter (· ≠ i)
def parties (G : Setting) : List (Party G) := List.finRange G.n
def pairNumber (i j : Party G) : ℕ := min (number i) (number j) + 2 ^ 12 * max (number i) (number j)

/-- A group description, less what is fixed at set-up: the group's name and the parties' identity keys. -/
structure Description (G : Setting) where (name : Bytes) (keys : Party G → G.W.identity.VK)
/-- The entries that a party sends in the four rounds. A session key is listed only if there are no pair keys. -/
structure FirstEntry where (nonce : Key) (coin : Dig) (deals : List Dig)
structure SecondEntry (G : Setting) where (ek : G.W.kem.EK) (coin : Key)
structure ThirdEntry (G : Setting) where
  (tags : List Dig) (rootId : Dig) (pairIds : List Dig) (sessionKey : Option G.W.identity.VK) (images : Option (Dig × List Wide))
inductive Entry (G : Setting) | one (e : FirstEntry) | two (e : SecondEntry G) | three (e : ThirdEntry G) | four (si : Option Seed)
abbrev Parcel (G : Setting) := G.W.kem.CT × List Key
structure Public (G : Setting) where
  (rho : Key) (sid : Dig) (ids : Party G → Dig × List Dig × Option G.W.identity.VK) (img : PieceSet G → Vec 6 Fq)
/-- Recovery data: the last view, the public values, and each party's certification (its box and signature). -/
structure RecoveryData (G : Setting) where (view : Dig) (publicValues : Public G) (certifications : Party G → Box × G.W.identity.Sig)
inductive DrawName (G : Setting) | nonce | role | kem | sig | m (j : ℕ) (ek : G.W.kem.EK)
abbrev DrawName.Ans : DrawName G → Type | role | kem => Dig | nonce | sig | m .. => Key
inductive Deal (G : Setting) | coin | root | seed (C : PieceSet G) | opening (V : Dig)
abbrev Deal.Ans : Deal G → Type | opening _ => Seed | coin | root | seed _ => Key
def DrawName.law : (x : DrawName G) → PMF x.Ans | role | kem | nonce | sig | m .. => unif _
def Deal.law : (x : Deal G) → PMF x.Ans | opening _ | coin | root | seed _ => unif _
def Setting.width (G : Setting) : ℕ := G.n + (pieceSets G).length
/-- The inputs of HK and HR, one constructor for each tag, with the fields that the tag frames. Two answers, pad and box, are longer than what a party
reads. -/
inductive Point (G : Setting)
  | identity (seed : Key) | description (p : Description G) | other (x : Bytes) | run (seed : Key) (V : Dig) (r : Key)
  | draw (sigma V : Dig) (x : DrawName G) | entry (e : Entry G) | round (V : Dig) (k j : ℕ) (e : Dig)
  | view (V : Dig) (k : ℕ) (es : List Dig) (common : Bytes) | pair (key : Key) (V : Dig) (i j : ℕ) (ct : G.W.kem.CT)
  | pad (p : Dig) | tag (p : Dig) (x : List Key) | give (p : Dig) | group (pid V pub : Dig) | publicValues (P : Public G)
  | mac (seed : Key) (gid : Dig) (i : ℕ) (secret : Bytes) | box (seed : Key) (mac : Dig) | certify (gid : Dig) (j : ℕ) (b : Box)
  | id (sid : Dig) | piece (sid : Dig) (C : PieceSet G) (r : Fin 64) | check (sid : Dig) (C : PieceSet G) (r : Fin 64)
  | pieceKey (seed : Key) (sid : Dig) (C : PieceSet G)
  | dealDraw (rs : Dig) (x : Deal G) | rootKey (root : Key) | coin (pid : Dig) (i : Party G) (c : Key)
  | dealDigest (pid : Dig) (i j : Party G) (payload : List Key) | rho (V : Dig) (coins : Party G → Key) | pairKey (p : Dig)
  | image (V : Dig) (i : Party G) (si : Seed)
abbrev Point.Ans : Point G → Type
  | identity _ | pieceKey .. | pairKey _ => Key
  | draw _ _ x => x.Ans
  | dealDraw _ x => x.Ans
  | pad _ => Fin G.width → Key
  | box .. => B (33 * G.width)
  | rootKey _ => Key × Key
  | rho .. => Key × Dig
  | image _ i _ => Dig × (Fin (dealtBy i).length → Wide)
  | description _ | other _ | run .. | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac ..
  | certify .. | id _ | piece .. | check .. | coin .. | dealDigest .. => Dig
def Point.law : (x : Point G) → PMF x.Ans
  | draw _ _ x => x.law
  | dealDraw _ x => x.law
  | identity _ | pieceKey .. | pairKey _ | pad _ | box .. | rootKey _ | rho .. | image .. | description _ | other _ | run ..
  | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac .. | certify .. | id _ | piece ..
  | check .. | coin .. | dealDigest .. => unif _

/-- The group that Check gives: its identifier, ρ with the matrix A, the images of the pieces, and the session keys if any. Its vector t is the sum of
the images, and its public key is that of ML-DSA-65 on ρ and the high part of t. -/
structure Group (G : Setting) where (gid : Dig) (rho : Key) (A : Mat) (img : PieceSet G → Vec 6 Fq) (vs : Party G → Option G.W.identity.VK)
def Group.key (g : Group G) : Vec 6 Fq := ∑ C, g.img C
def Group.pk (g : Group G) : PK := ⟨g.rho, g.A, high g.key⟩
/-- What a signer reads of its secrets: its number, the second half of HR(root/key), and the pieces that it holds. -/
structure Share (G : Setting) where (i : Party G) (ks : Key) (E : PieceSet G → Pair)
/-- The calls of a signer: the hash of its form, the hash H of FIPS 204, and F under its own key or a pair key. -/
inductive Ask (G : Setting) (P : Type) | h (x : P) | f (y : Bytes) | own (u : Use) | pair (j : Party G) (u : Use)
abbrev Ask.Reply {P : Type} (A : P → Type) : Ask G P → Type | h x => A x | f _ => Out | own u => u.Ans | pair _ u => u.Ans
/-- A signing form: the inputs of its hash with their laws, its requests and replies, the record that a party keeps under a key, and one step. -/
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Record : Type) (empty : Record)
  (step : Group G → Share G → (x : Req) → Record → Prog (Ask G P) (Ask.Reply A) (Rep x × Record))
/-- A win: a predicate on the parties' records under the group's identifier, the formatted message and the challenge input of the forgery. -/
abbrev Win (T : Signer G) := (Party G → T.Record) → (msg input : Bytes) → Prop

variable {T : Signer G}
/-- The public oracles: HK and HR, ExpandA, the hash of the signing form, and H. -/
inductive Ora (T : Signer G) | h (x : Point G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
/-- Code on the oracles, and code that may fail. -/
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Point G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expandA (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f
end RimeCapped.Keygen
