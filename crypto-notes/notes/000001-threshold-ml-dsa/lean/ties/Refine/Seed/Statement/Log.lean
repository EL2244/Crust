import Refine.Seed.Statement.Table
import Refine.Seed.Statement.Open
import Refine.Mldsa.Abs

/-!
# Posts on the log refine their format

A field on the wire follows its length in four bytes. A party's reply is two or more fields: the head, the signature
and one part for each party, or no part. The head holds the step, the number of parts, their digests and the body, and
the signature covers the hash of the run, the sender and the head. The coordinator gives each reader, for each sender
in turn, the sender's number, the head, the signature and the reader's part. The claims say that the public calls of log.rs
and wire.rs but wipe_stack, and the private sized and check, return, with no panic on any bytes that arrive, the values defined here, and what these values mean: a
reader gets one post a sender at most, signed and of the right step, and a post that was written reads back.
-/

namespace Refine.Seed.Log

open Aeneas Aeneas.Std Aeneas.Std.WP varve

/-! ## Outside calls -/

/-- Pure functions for H(part; ·), H(post; ·), and ML-DSA's Sign and Verify on a context and a message. -/
structure Calls where
  part : List ℕ → Dig
  post : Dig → ℕ → List ℕ → Dig
  sign : ext.SigningKey → List ℕ → List ℕ → Key → Option (List ℕ)
  verify : mldsa.verify.PublicKey → List ℕ → List ℕ → List ℕ → Bool

/-- A signing key holds the expansion of a secret key of ML-DSA, as key generation and SigningKey::expand give it. -/
def SigningOk (k : ext.SigningKey) : Prop := ∃ sk, Refine.Mldsa.IsSigning k.1 sk
/-- A public key holds the expansion of an encoded key of ML-DSA, as PublicKey::expand gives it. -/
def PublicOk (k : mldsa.verify.PublicKey) : Prop := ∃ pk, Refine.Mldsa.IsPublic k pk

/-- The code's calls return, with the values of H. Sign and Verify are asked to return on expanded keys alone, which is the premise of `SignsExpanded` and
`VerifiesExpanded` on the crate mldsa (lean/ties/Refine/Mldsa/Statement.lean).
ML-DSA's code may panic on another value of the key's type. -/
def CallsAre [varve.Ext] (H : Calls) : Prop :=
  (∀ b, hash.part b ⦃ d => dig d = H.part (Rust.nats b.val) ⦄) ∧
  (∀ run j b, hash.post run j b ⦃ d => dig d = H.post (dig run) j.val (Rust.nats b.val) ⦄) ∧
  (∀ k c m rnd, SigningOk k → ext.sign k c m rnd ⦃ s =>
    s.map (fun y => Rust.nats y.val) = H.sign k (Rust.nats c.val) (Rust.nats m.val) (key rnd) ⦄) ∧
  ∀ k c m s, PublicOk k →
    ext.verify k c m s ⦃ y => y = H.verify k (Rust.nats c.val) (Rust.nats m.val) (Rust.nats s.val) ⦄

/-! ## Fields -/

/-- A range of places: the first, and the one after the last. -/
abbrev Range := ℕ × ℕ
/-- The bytes in a range. -/
def within (b : List ℕ) (x : Range) : List ℕ := (b.take x.2).drop x.1
/-- The number in four bytes from place a on, low byte first. -/
def lengthAt (b : List ℕ) (a : ℕ) : ℕ :=
  b.getD a 0 + 2 ^ 8 * b.getD (a + 1) 0 + 2 ^ 16 * b.getD (a + 2) 0 + 2 ^ 24 * b.getD (a + 3) 0
/-- A field: the low 32 bits of the length, then the bytes. -/
def frame (x : List ℕ) : List ℕ :=
  [x.length % 256, x.length / 2 ^ 8 % 256, x.length / 2 ^ 16 % 256, x.length / 2 ^ 24 % 256] ++ x
/-- The length fits in four bytes. -/
def Short (x : List ℕ) : Prop := x.length < 2 ^ 32
/-- The range of the field at place a, if it ends within b. -/
def fieldAt (b : List ℕ) (a : ℕ) : Option Range :=
  if a + 4 + lengthAt b a ≤ b.length then some (a + 4, a + 4 + lengthAt b a) else none
/-- The bytes of a digest. -/
def bytesOf (d : Dig) : List ℕ := List.ofFn fun i => (d i).val
/-- The first count digests in a head, after its two first bytes. -/
def digestsIn (head : List ℕ) (count : ℕ) : List Dig :=
  (List.range count).map fun j i => .ofNat 256 (head.getD (2 + 48 * j + i.val) 0)

/-! ## Replies and deliveries -/

variable (H : Calls)

/-- The context of each signature on a post. -/
def context : List ℕ := "varve-seed/post".toList.map Char.toNat
/-- The head of a post. -/
def headOf (step : ℕ) (body : List ℕ) (parts : List (List ℕ)) : List ℕ :=
  [step, parts.length % 256] ++ parts.flatMap (fun p => bytesOf (H.part p)) ++ body
/-- The digest that party j signs. -/
def idOf (run : Dig) (j step : ℕ) (body : List ℕ) (parts : List (List ℕ)) : Dig :=
  H.post run (j % 256) (headOf H step body parts)
/-- Party j has a key in the ring, and its first key there verifies the signature. -/
def signedBy (keys : setup.Keyring) (j : ℕ) (c m s : List ℕ) : Bool :=
  (((Rust.nats keys.parties.val).idxOf? j).bind (keys.keys.val[·]?)).any (H.verify · c m s)
/-- A reply. -/
def replyOf (head sig : List ℕ) (parts : List (List ℕ)) : List ℕ := frame head ++ frame sig ++ parts.flatMap frame
/-- The reply that party j writes, or none if signing fails. -/
def written (k : ext.SigningKey) (j : ℕ) (run : Dig) (step : ℕ) (body : List ℕ) (parts : List (List ℕ)) (rnd : Key) :
    Option (List ℕ) :=
  (H.sign k context (bytesOf (idOf H run j step body parts)) rnd).map (replyOf (headOf H step body parts) · parts)
/-- The reply b has this head, signature and parts and nothing else, and the head names exactly these parts. -/
def Whole (b head sig : List ℕ) (parts : List (List ℕ)) : Prop :=
  b = replyOf head sig parts ∧ Short head ∧ Short sig ∧ (∀ p ∈ parts, Short p) ∧
  2 + 48 * parts.length ≤ head.length ∧ head.getD 1 0 = parts.length ∧ digestsIn head parts.length = parts.map H.part

/-- The k-th field after the range x. -/
def fieldAfter (b : List ℕ) : ℕ → Range → Option Range
  | 0, x => some x
  | k + 1, x => (fieldAt b x.2).bind (fieldAfter b k)
/-- The head, the signature and the part for reader r in a reply. The part is empty if the reply has none for r. -/
def pieces (b : List ℕ) (r : ℕ) : Option (Range × Range × Range) :=
  (fieldAt b 0).bind fun head => (fieldAt b head.2).map fun sig =>
    (head, sig, (fieldAfter b r (sig.2, sig.2)).getD (sig.2, sig.2))
/-- A sender with the bytes of its head, its signature and the reader's part. -/
abbrev Item := ℕ × List ℕ × List ℕ × List ℕ
/-- The bytes of an item in a delivery. -/
def itemBytes (e : Item) : List ℕ := e.1 % 256 :: (frame e.2.1 ++ frame e.2.2.1 ++ frame e.2.2.2)
/-- What reader r gets of the replies of parties 1, 2, and so on: an item for each reply with a head and a signature. -/
def passed (replies : List (List ℕ)) (r : ℕ) : List Item := replies.zipIdx.filterMap fun (b, i) =>
  (pieces b r).map fun x => (i + 1, within b x.1, within b x.2.1, within b x.2.2)
/-- The delivery to reader r. -/
def delivered (replies : List (List ℕ)) (r : ℕ) : List ℕ := (passed replies r).flatMap itemBytes

/-! ## Reading -/

/-- An entry of a delivery: the sender, and the ranges of the head, the signature and the part. -/
structure Entry where
  sender : ℕ
  (head sig part : Range)

/-- The entries from place a on, each a byte for the sender and three fields. None if the framing breaks anywhere. (A
field ends after its place, so the test a < part.2 always passes.) -/
def entriesFrom (b : List ℕ) (a : ℕ) : Option (List Entry) :=
  if a < b.length then
    (fieldAt b (a + 1)).bind fun head => (fieldAt b head.2).bind fun sig => (fieldAt b sig.2).bind fun part =>
      if a < part.2 then (entriesFrom b part.2).map (⟨b.getD a 0, head, sig, part⟩ :: ·) else none
  else some []
termination_by b.length - a

/-- A post, with ranges of the delivery in place of bytes. -/
structure Posted where
  sender : ℕ
  id : Dig
  parts : List Dig
  (body sig : Range)
  part : Option Range
  twice : Bool

/-- The post of an entry, if its head has this step and is signed. A head that names no part or n parts and holds their
digests gives its body and parts, and the part counts if parts are named and it has the digest at the reader's place.
Any other signed head gives a post with one zero digest for a part that never comes, and no body. -/
def accept (n : ℕ) (keys : setup.Keyring) (run : Dig) (step r : ℕ) (b : List ℕ) (e : Entry) : Option Posted :=
  let head := within b e.head
  let count := head.getD 1 0
  let id := H.post run (e.sender % 256) head
  if head ≠ [] ∧ head.getD 0 0 = step ∧ signedBy H keys e.sender context (bytesOf id) (within b e.sig) then
    if 2 ≤ head.length ∧ (count = 0 ∨ count = n) ∧ 2 + 48 * count ≤ head.length then
      some ⟨e.sender, id, digestsIn head count, (e.head.1 + 2 + 48 * count, e.head.2), e.sig,
        if count ≠ 0 ∧ (digestsIn head count)[r - 1]? = some (H.part (within b e.part)) then some e.part else none, false⟩
    else some ⟨e.sender, id, [0], (e.head.2, e.head.2), e.sig, none, false⟩
  else none
/-- The first of the posts l from party j, marked if j has another among them with another digest. Its part is that of
the last copy with its digest whose part came. -/
def firstOf (l : List Posted) (j : ℕ) : Option Posted :=
  (l.find? (·.sender = j)).map fun p =>
    let tw := l.any fun q => q.sender = j ∧ q.id ≠ p.id
    let pt := (l.filter fun q => q.sender = j ∧ q.id = p.id).reverse.findSome? (·.part)
    { p with twice := tw, part := pt }
/-- The posts of a delivery: for the parties 1 to n in turn, the first accepted post. None if the framing breaks. -/
def posts (n : ℕ) (keys : setup.Keyring) (run : Dig) (step r : ℕ) (b : List ℕ) : Option (List Posted) :=
  (entriesFrom b 0).map fun es => (List.range' 1 n).filterMap (firstOf (es.filterMap (accept H n keys run step r b)))

/-- A post as a value: the digest that its sender signed, the digests of its parts, its body, its signature, the
reader's part if it came, and whether the sender signed another post of this step. -/
structure Message where
  id : Dig
  parts : List Dig
  (body sig : List ℕ)
  part : Option (List ℕ)
  twice : Bool
/-- The inbox of a round: the post of the party at each point, if any. -/
def inbox (b : List ℕ) (ps : List Posted) (j : F) : Option Message :=
  (ps.find? fun p => (p.sender : F) = j).map fun p =>
    ⟨p.id, p.parts, within b p.body, within b p.sig, p.part.map (within b), p.twice⟩

/-! ## Rust values -/

def range (s : log.Span) : Range := (s.«from».val, s.«to».val)
def posted (p : log.Post) : Posted :=
  ⟨p.sender.val, dig p.id, p.parts.val.map dig, range p.body, range p.signature, p.part.map range, p.twice⟩
def strings (l : Slice (alloc.vec.Vec U8)) : List (List ℕ) := l.val.map fun x => Rust.nats x.val
/-- A result, or the kind of abort. -/
def outcome {α β : Type} (f : α → β) : core.result.Result α Abort → β ⊕ Abort
  | .Ok x => .inl (f x)
  | .Err e => .inr e
/-- The ring has an expanded key for each of its parties. -/
def KeysOk (keys : setup.Keyring) : Prop := keys.parties.length = keys.keys.length ∧ ∀ k ∈ keys.keys.val, PublicOk k

/-! ## The claims on the code -/

/-- Reads of fields whose place the caller has checked, and of a field at any place. -/
def Wire : Prop :=
  (∀ (b : Slice U8) (a : Usize), a.val + 48 ≤ b.length → wire.digest_at b a ⦃ r => r.val = (b.val.drop a.val).take 48 ⦄) ∧
  (∀ (b : Slice U8) (a : Usize), a.val + 32 ≤ b.length → wire.key_at b a ⦃ r => r.val = (b.val.drop a.val).take 32 ⦄) ∧
  (∀ (b : Slice U8) (a : Usize), a.val + 4 ≤ b.length →
    wire.length_at b a ⦃ r => r.val = lengthAt (Rust.nats b.val) a.val ⦄) ∧
  (∀ a b, wire.same a b ⦃ r => r = true ↔ a.val = b.val ⦄) ∧
  ∀ b a, log.sized b a ⦃ r => r.map range = fieldAt (Rust.nats b.val) a.val ⦄

/-- Rings of keys, and the test of a signature on a post with no parts. -/
def Keyrings [varve.Ext] : Prop :=
  setup.Keyring.new ⦃ r => r.parties.val = [] ∧ r.keys.val = [] ⦄ ∧
  (∀ (keys : setup.Keyring) j k, keys.parties.length = keys.keys.length → keys.keys.length < Usize.max →
    setup.Keyring.add keys j k ⦃ r =>
    r.parties.val = keys.parties.val ++ [j] ∧ r.keys.val = keys.keys.val ++ [k] ⦄) ∧
  ∀ H keys, CallsAre H → KeysOk keys →
    (∀ j c m s, setup.Keyring.signed keys j c m s ⦃ y =>
      y = signedBy H keys j.val (Rust.nats c.val) (Rust.nats m.val) (Rust.nats s.val) ⦄) ∧
    ∀ run step j (body : Slice U8) s, 2 + body.length ≤ Usize.max → log.signed keys run step j body s ⦃ y =>
      y = signedBy H keys j.val context (bytesOf (idOf H (dig run) j.val step.val (Rust.nats body.val) []))
        (Rust.nats s.val) ⦄

/-- Writing a post under an expanded key. The head and the reply fit in memory. The one abort is Signing. -/
def Writing [varve.Ext] : Prop := ∀ H, CallsAre H →
  (∀ b, log.part_digest b ⦃ d => dig d = H.part (Rust.nats b.val) ⦄) ∧
  ∀ run j step (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)), 2 + 48 * parts.length + body.length ≤ Usize.max →
    log.id_of run j step body parts ⦃ d =>
      dig d = idOf H (dig run) j.val step.val (Rust.nats body.val) (strings parts) ⦄ ∧
    ∀ k rnd, SigningOk k → let w := written H k j.val (dig run) step.val (Rust.nats body.val) (strings parts) (key rnd)
      (∀ x ∈ w, x.length ≤ Usize.max) → log.seal k j run step body parts rnd ⦃ r =>
        outcome (fun y => Rust.nats y.val) r = w.elim (.inr .Signing) .inl ⦄

/-- The coordinator, on any replies: the test that a reply is whole, the cut of a reply for one reader, and the
delivery, which fits in memory. -/
def Coordinator [varve.Ext] : Prop :=
  (∀ H, CallsAre H → ∀ b, log.whole b ⦃ y => y = true ↔ ∃ head sig parts, Whole H (Rust.nats b.val) head sig parts ⦄) ∧
  (∀ b r, log.cut b r ⦃ x => x.map (fun y => (range y.1, range y.2)) =
    (pieces (Rust.nats b.val) r.val).map fun y => ((0, y.2.1.2), y.2.2) ⦄) ∧
  (∀ j (signed part : Slice U8) (out : alloc.vec.Vec U8), out.length + signed.length + part.length + 5 ≤ Usize.max →
    log.entry j signed part out ⦃ y => Rust.nats y.val =
      Rust.nats out.val ++ j.val % 256 :: (Rust.nats signed.val ++ frame (Rust.nats part.val)) ⦄) ∧
  ∀ (replies : Slice (alloc.vec.Vec U8)) r, replies.length < 2 ^ 16 →
    (replies.val.map fun x => x.length + 5).sum ≤ Usize.max →
    log.deliver replies r ⦃ y => Rust.nats y.val = delivered (strings replies) r.val ⦄

/-- Reading any delivery, by any reader, for fewer than 2^16 - 1 parties. A reader outside 1 to n gets Order. For the
others the one abort is Malformed, and it comes exactly when the framing breaks. All ranges of the posts lie in the
delivery. -/
def Reading [varve.Ext] : Prop :=
  (∀ H (n : Usize) keys run step (r : U16) (b : Slice U8), CallsAre H → KeysOk keys →
    (1 ≤ r.val → r.val ≤ n.val → ∀ j head sig part, Within b.val head → Within b.val sig → Within b.val part →
      log.check n keys run step r b j head sig part ⦃ p => p.map posted =
        accept H n.val keys (dig run) step.val r.val (Rust.nats b.val) ⟨j.val, range head, range sig, range part⟩ ⦄) ∧
    (n.val + 1 < 2 ^ 16 → log.read n keys run step r b ⦃ x =>
      outcome (fun y => y.val.map posted) x = (if 1 ≤ r.val ∧ r.val ≤ n.val then
        (posts H n.val keys (dig run) step.val r.val (Rust.nats b.val)).elim (.inr .Malformed) .inl else .inr .Order) ∧
      ∀ y, x = .Ok y → ∀ p ∈ y.val, Within b.val p.body ∧ Within b.val p.signature ∧ ∀ s ∈ p.part, Within b.val s ⦄)) ∧
  (∀ (ps : Slice log.Post) j, log.by ps j ⦃ r => r.map (·.val) = (ps.val.map (·.sender)).idxOf? j ⦄) ∧
  ∀ (ps : Slice log.Post) (b body : Slice U8), (∀ p ∈ ps.val, Within b.val p.body) →
    log.count ps b body ⦃ r => r.val = ps.val.countP fun p => p.parts.val = [] ∧ spanOf b.val p.body = Rust.nats body.val ⦄

/-! ## What the values mean -/

/-- The framing holds exactly if the bytes are items in turn, with short fields. -/
def EntriesMean : Prop := ∀ (b : List ℕ) (items : List Item), (∀ x ∈ b, x < 256) →
  ((entriesFrom b 0).map (·.map fun e => (e.sender, within b e.head, within b e.sig, within b e.part)) = some items ↔
    b = items.flatMap itemBytes ∧ ∀ e ∈ items, e.1 < 256 ∧ Short e.2.1 ∧ Short e.2.2.1 ∧ Short e.2.2.2)

/-- Two entries of party j in the delivery b have different heads with the one digest d. -/
def Clash (H : Calls) (run : Dig) (j : ℕ) (b : List ℕ) (d : Dig) : Prop :=
  ∃ es ∈ entriesFrom b 0, ∃ x ∈ es, ∃ y ∈ es, x.sender = j ∧ y.sender = j ∧ within b x.head ≠ within b y.head ∧
    H.post run j (within b x.head) = d ∧ H.post run j (within b y.head) = d

/-- The posts of a delivery have rising senders within 1 to n, so the inbox shows each of them. Each was signed by its
sender on the hash of the run, its own number, the step, the digests of the parts and the body, and names no part or n
parts; or the head of its entry is malformed, and it stands with one zero digest, no body and no part. A part that came
has the signed digest at the reader's place. The clauses on the part fail only where two heads of the sender clash. A post is marked only
if another digest of a head with this step has some signature that passes under its sender's key. This clause does not place that head and signature in the delivery, and Marks does. -/
def PostsMean : Prop := ∀ (H : Calls) n keys run step r (b : List ℕ), (∀ x ∈ b, x < 256) →
  ∀ ps ∈ posts H n keys run step r b,
    (ps.map (·.sender)).Pairwise (· < ·) ∧ (∀ p ∈ ps, 1 ≤ p.sender ∧ p.sender ≤ n ∧ p.sender < 256 ∧
      inbox b ps p.sender = some ⟨p.id, p.parts, within b p.body, within b p.sig, p.part.map (within b), p.twice⟩) ∧
    ∀ j, ∀ m ∈ inbox b ps j, 1 ≤ j.val ∧ j.val ≤ n ∧
      ((m.id = H.post run j.val ([step, m.parts.length] ++ m.parts.flatMap bytesOf ++ m.body) ∧
          (m.parts.length = 0 ∨ m.parts.length = n)) ∨
        (m.parts = [0] ∧ m.body = [] ∧ (m.part = none ∨ Clash H run j.val b m.id) ∧
          ∃ es ∈ entriesFrom b 0, ∃ e ∈ es, let head := within b e.head
            e.sender = j.val ∧ head.head? = some step ∧ m.id = H.post run j.val head ∧
              ¬ (2 ≤ head.length ∧ (head.getD 1 0 = 0 ∨ head.getD 1 0 = n) ∧ 2 + 48 * head.getD 1 0 ≤ head.length))) ∧
      signedBy H keys j.val context (bytesOf m.id) m.sig ∧
      (∀ x ∈ m.part, m.parts[r - 1]? = some (H.part x) ∨ Clash H run j.val b m.id) ∧
      (m.twice → ∃ head sig, head.head? = some step ∧ H.post run j.val head ≠ m.id ∧
        signedBy H keys j.val context (bytesOf (H.post run j.val head)) sig)

/-- A reply that was written is whole, and a whole reply gives each reader its head, its signature and the part at the
reader's place, empty if there is none. So on a log that admits only whole replies, which deliver does not test, no party can keep a part from some readers alone. -/
def WholeMeans : Prop := ∀ H : Calls,
  (∀ step body sig parts, parts.length < 256 → Short (headOf H step body parts) → Short sig → (∀ p ∈ parts, Short p) →
    Whole H (replyOf (headOf H step body parts) sig parts) (headOf H step body parts) sig parts) ∧
  ∀ b head sig parts r, Whole H b head sig parts → 1 ≤ r →
    (pieces b r).map (fun x => (within b x.1, within b x.2.1, within b x.2.2)) = some (head, sig, parts.getD (r - 1) [])

/-- A post reads back. Whatever the other replies hold, the delivery is well framed, and if party i + 1 wrote a post
whose signature passes, each reader finds that post, with its own part and no mark. -/
def RoundTrip : Prop := ∀ (H : Calls) n keys run step r (replies : List (List ℕ)),
  n < 256 → replies.length ≤ n → 1 ≤ r → r ≤ n → (∀ b ∈ replies, ∀ x ∈ b, x < 256) →
  ∃ ps ∈ posts H n keys run step r (delivered replies r), ∀ i body sig parts,
    replies[i]? = some (replyOf (headOf H step body parts) sig parts) → parts.length = 0 ∨ parts.length = n →
    Short (headOf H step body parts) → Short sig → (∀ p ∈ parts, Short p) →
    signedBy H keys (i + 1) context (bytesOf (idOf H run (i + 1) step body parts)) sig →
      inbox (delivered replies r) ps (i + 1 : ℕ) =
        some ⟨idOf H run (i + 1) step body parts, parts.map H.part, body, sig, parts[r - 1]?, false⟩

/-- What read keeps of a delivery: a post is marked twice exactly when an accepted entry of its sender has another id;
its part came exactly when the part of an accepted copy with its id came, and is the part of the last such copy; the
first accepted entry of each sender within 1 to n is read, wherever the delivery holds it; and each post is that of an
accepted entry, but for its mark and its part. -/
def Marks : Prop := ∀ (H : Calls) n keys run step r (b : List ℕ) es, entriesFrom b 0 = some es →
  ∀ ps, posts H n keys run step r b = some ps →
    (∀ p ∈ ps, (p.twice ↔ ∃ e ∈ es, e.sender = p.sender ∧ ∃ q ∈ accept H n keys run step r b e, q.id ≠ p.id)) ∧
    (∀ p ∈ ps, (p.part.isSome ↔
        ∃ e ∈ es, e.sender = p.sender ∧ ∃ q ∈ accept H n keys run step r b e, q.id = p.id ∧ q.part.isSome) ∧
      ∀ x ∈ p.part, ∃ pre e post, es = pre ++ e :: post ∧ e.sender = p.sender ∧
        (∃ q ∈ accept H n keys run step r b e, q.id = p.id ∧ q.part = some x) ∧
        ∀ d ∈ post, d.sender = p.sender → ∀ q ∈ accept H n keys run step r b d, q.id = p.id → q.part = none) ∧
    (∀ pre e post q, es = pre ++ e :: post → 1 ≤ e.sender → e.sender ≤ n → accept H n keys run step r b e = some q →
      (∀ d ∈ pre, d.sender = e.sender → accept H n keys run step r b d = none) →
        ∃ t pt, {q with twice := t, part := pt} ∈ ps) ∧
    ∀ p ∈ ps, ∃ e ∈ es, ∃ q ∈ accept H n keys run step r b e, p = {q with twice := p.twice, part := p.part}

/-- All readers see the same posts. Whatever the replies hold, the inboxes of two readers agree on each party's post,
its digest, parts, body, signature and mark, and differ at most in the part. -/
def SameForAll : Prop := ∀ (H : Calls) n keys run step r r' (replies : List (List ℕ)),
  n < 256 → replies.length ≤ n → (∀ b ∈ replies, ∀ x ∈ b, x < 256) →
  ∃ ps ∈ posts H n keys run step r (delivered replies r), ∃ ps' ∈ posts H n keys run step r' (delivered replies r'),
    ∀ j, (inbox (delivered replies r) ps j).map ({ · with part := none }) =
      (inbox (delivered replies r') ps' j).map ({ · with part := none })

/-- All claims on the log. -/
def Claim : Prop := Wire ∧ (∀ [varve.Ext], Keyrings ∧ Writing ∧ Coordinator ∧ Reading) ∧
  EntriesMean ∧ PostsMean ∧ Marks ∧ WholeMeans ∧ RoundTrip ∧ SameForAll

end Refine.Seed.Log
