import Refine.ChainBoard.Spec.Board
import Refine.Seed.Statement.Log
import Refine.Seed.Statement.Parse

/-!
# The rules of a session from its set-up

Sizes follow from the plan, and signatures are tested as the crates varve and varve-keys test them
(Refine.Seed.Statement). Steps bear the numbers of these crates, as in section 4 of specs/simplex-prepared.md.
-/

noncomputable section
namespace Refine.ChainBoard.Spec

open Aeneas.Std varve Finset Classical
open Refine.Seed (packedLen columnsOf pairsLen rowsOf padAt padLen headOf Digests dig)
open Refine.Seed.Log (bytesOf signedBy)

/-- A number in n bytes, high byte first. -/
def be (n k : ℕ) : Bytes := (List.range n).map fun i => k / 256 ^ (n - 1 - i) % 256
/-- A set of parties in 16 bytes, with party j at bit j - 1. -/
def bitmap (S : Parties) : Bytes :=
  (List.range 16).map fun i => ∑ b ∈ range 8, if 8 * i + b + 1 ∈ S then 2 ^ b else 0
/-- The 48 bytes from place a. -/
def digAt (b : Bytes) (a : ℕ) : Dig := fun i => .ofNat 256 (b.getD (a + i.val) 0)

/-- The context string of entries. -/
def context : Bytes := "simplex-prepared/entry".toList.map Char.toNat
/-- The kind and all fields but the signature and the cover. -/
def Entry.fields : Entry → Bytes
  | .post r j p _ => 0 :: (be 2 r ++ be 2 j ++ p.step :: (be 4 p.size ++ bytesOf p.digest))
  | .heads r j H P _ => 1 :: (be 2 r ++ be 2 j ++ bitmap H ++ bitmap P)
  | .shows r j size d _ => 2 :: (be 2 r ++ be 2 j ++ be 4 size ++ bytesOf d)
  | .bundles r j B _ => 3 :: (be 2 r ++ be 2 j ++ bitmap B)
  | .root r _ _ => 4 :: bytesOf r
def Entry.sig : Entry → Bytes
  | .post _ _ _ s | .heads _ _ _ _ s | .shows _ _ _ _ s | .bundles _ _ _ s | .root _ _ s => s
/-- The entry under another signature. -/
def Entry.under : Entry → Bytes → Entry
  | .post r j p _, s => .post r j p s
  | .heads r j H P _, s => .heads r j H P s
  | .shows r j size d _, s => .shows r j size d s
  | .bundles r j B _, s => .bundles r j B s
  | .root r c _, s => .root r c s

variable (st : setup.Setup)

/-- What a member signs for an entry: the name of the session, the kind and the fields. -/
def message (e : Entry) : Bytes := Rust.nats st.sid.val ++ e.fields

/-- The bytes of one slice of a list of values. -/
def slice (values : ℕ) : ℕ := packedLen (columnsOf st.f.val values)

/-- The bound on a part: a ciphertext and a share for the dealings (steps 2 and 18), and a slice for the entries of the
table (8), the squares (20) and the keys (25). -/
def maxPart (step : ℕ) : ℕ :=
  let pl := st.plan
  let active := st.t.val - st.f.val
  if step = 2 then 1568 + packedLen (pairsLen pl + 246 + 64)
  else if step = 8 then slice st (21 * st.n.val * rowsOf pl + st.f.val * padAt pl (rowsOf pl + 1))
  else if step = 18 then 1568 + 2 * packedLen ((pl.count.val * 8268 + active - 1) / active + 64)
  else if step = 20 then slice st (pl.count.val * 8224)
  else if step = 25 then slice st (pl.count.val * 1229)
  else 0

/-- The bound on a signed head: framing, a digest for each party, the body and a signature. -/
def maxHead (step : ℕ) : ℕ :=
  let pl := st.plan
  let f := st.f.val
  let body :=
    if step = 1 then 1568 + 2 * 4700
    else if step = 4 then f * (48 + maxPart st 2)
    else if step = 5 then f * (1568 + packedLen (pairsLen pl))
    else if step = 8 then packedLen (21 * rowsOf pl * f)
    else if step = 9 then maxPart st 8
    else if step = 21 then 48 + maxPart st 20
    else if step = 24 then packedLen (pl.count.val * 44)
    else if step = 26 then maxPart st 25
    else 1568 + packedLen (3 * st.n.val * 64)
  8 + 48 * st.n.val + body + 4700

/-- A cover is a head and the top of the tree of rows. If they hash to the root, the table takes the head, a ciphertext
for each missing party and helper, and the packed rows. -/
def tableSize (D : Digests) (root : Dig) (cover : Bytes) : Option ℕ :=
  let head := cover.take (cover.length - 48)
  if 48 ≤ cover.length ∧ D.root head (digAt cover (cover.length - 48)) = root then
    (headOf st (head.map fun x => Rust.unbyte (.ofNat 256 x))).map fun (_, dealers, missing, helpers, _) =>
      let helped := missing.length * helpers.length
      545 + 1568 * helped + ∑ u ∈ Icc 1 (rowsOf st.plan), packedLen (21 * dealers.length +
        padLen st.plan u * (dealers.length - st.t.val) + (padLen st.plan u + 21) * helped)
  else none

/-- Pure functions for the hashes and for ML-DSA that the board reaches through varve and varve-keys. -/
structure Calls extends Refine.Seed.Log.Calls, Digests where
  shown : Dig → Dig → Dig

/-- The proof holds T signatures of 3,309 bytes, each after its signer, with rising signers, on posts of this step
whose body is the root. This repeats Refine.Seed.Session.Proves of lean/ties/Refine/Seed/Statement/Session.lean. -/
def Proves (H : Refine.Seed.Log.Calls) (step : ℕ) (root : Dig) (b : Bytes) : Prop :=
  b.length = st.t.val * 3310 ∧ (0 :: (List.range st.t.val).map fun k => b.getD (3310 * k) 0).IsChain (· < ·) ∧
  ∀ k < st.t.val, signedBy H st.keys (b.getD (3310 * k) 0) Refine.Seed.Log.context
    (bytesOf (Refine.Seed.Log.idOf H (dig st.sid) (b.getD (3310 * k) 0) step (bytesOf root) []))
    ((b.drop (3310 * k + 1)).take 3309)

/-- The rules of the session with this set-up. An entry bears its named party's signature on the message, the root of a
table bears T signatures on it under step 10, and the root of keys T signatures on both roots under step 27. -/
def rulesOf (H : Calls) : Rules where
  n := st.n.val
  f := st.f.val
  t := st.t.val
  keys := st.plan.count.val
  maxPart := maxPart st
  maxHead := maxHead st
  Authentic e := ∀ x ∈ e.place, signedBy H.toCalls st.keys x.2.2 context (message st e) e.sig
  tableSize := tableSize st H.toDigests
  TableSigned root proof := Proves st H.toCalls 10 root proof
  KeysSigned table root proof := Proves st H.toCalls 27 (H.shown table root) proof

end Refine.ChainBoard.Spec
