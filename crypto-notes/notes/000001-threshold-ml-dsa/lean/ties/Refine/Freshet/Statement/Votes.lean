import Refine.Freshet.Statement.Values
/-!
# Freshet on bytes: the two votes, the test of a notarization and the verifier

One function for each step, from the state and the incoming bytes to the reply and the next state, or to the kind of refusal.
A step that refuses leaves the state as it was.
-/
noncomputable section
namespace Refine.Freshet.Spec
open Common Rust Classical
open Refine.Nilas (field)
open Refine.RangeKeys.Spec (Vals cut zeros pack)
variable [Lock] (O : Oracles)

/-! ## The hashes of a view -/

def digest (tab M : Bytes) : Bytes := bytesG O "freshet/digest" (tab ++ M) 64
def multiplier (dig : Bytes) (k : ℕ) : F := ofVals (valsG O "freshet/multipliers" dig 0 18) (9 * k)
def spice (seed : Bytes) (lock : ℕ) (dig : Bytes) : Bytes := bytesG O "freshet/spice" (seed ++ le 1 lock ++ dig) 16
/-- The tag of voter i on the value that the row of j takes at i. -/
def tag (dig : Bytes) (lock : ℕ) (sp : Bytes) (i j : ℕ) (y : F) : Bytes :=
  bytesG O "freshet/tag" (dig ++ le 1 lock ++ sp ++ le 1 i ++ le 1 j ++ enc y) 10
/-- The check of voter i on its value of the opened polynomial. -/
def check (dig : Bytes) (lock i : ℕ) (y : F) : Bytes :=
  if lock = 0 then bytesG O "freshet/check" (dig ++ le 1 i ++ enc y) 32 else bytesG O "freshet/key" (dig ++ le 1 i ++ enc y) 24
def salt (dig : Bytes) (p : List F) : Bytes := bytesG O "freshet/salt" (dig ++ encs p) 48
def pad (dig : Bytes) (i : ℕ) (y : F) (n : ℕ) : Vals := valsG O "freshet/pad" (dig ++ le 1 i ++ enc y) 0 n

/-! ## The notarization -/

/-- The body that a voter signs. -/
def statement (tab chk M : Bytes) : Bytes := [12] ++ tab ++ chk ++ M
/-- The head of a notarization, before its signatures are tested. -/
structure Claim where (tab dig : Bytes) (poly : List F) (salt message : Bytes)
/-- A notarization that passed. -/
structure Opened where (tab dig salt message : Bytes)
def readClaim (s : Setting) (M head : Bytes) : Except Abort Claim :=
  if head.length ≠ s.claimLen then .error .Malformed else do
    let p ← readElems head 64 (s.f + 1)
    let dig := digest O (head.take 64) M
    pure ⟨head.take 64, dig, p, salt O dig p, M⟩
/-- The body that party i must have signed. -/
def Claim.body (c : Claim) (i : ℕ) : Bytes := statement c.tab (check O c.dig 0 i (valueAt c.poly i)) c.message
def Claim.accept (c : Claim) : Opened := ⟨c.tab, c.dig, c.salt, c.message⟩
/-- The whole test, on the head and a list of T signatures. -/
def checkClaim (s : Setting) (m : Members) (M x : Bytes) : Except Abort Opened :=
  if x.length < s.claimLen then .error .Malformed else do
    let c ← readClaim O s M (x.take s.claimLen)
    let list := x.drop s.claimLen
    match signers s s.t list with
    | none => .error .Malformed
    | some who =>
      if ∀ j < who.length, m.Signed O who[j]! (c.body O who[j]!) (signature s list j) then pure c.accept
      else .error .Signature
/-- The place and entry of the view, the message representative, the commitment hash (in its first 48 bytes) and the
challenge. -/
structure Challenge where (place : ℕ) (entry : Entry) (mu ct : Bytes) (c : Fin 256 → ℤ)
/-- The steps of FIPS 204 on salt and message under the empty context, with the outside call of H. SampleInBall reads one answer of 256 bytes, and keeps a
lighter challenge if they run out. -/
def Opened.challenge (o : Opened) (T : Table) : Except Abort Challenge :=
  if o.tab ≠ T.tab then .error .Table else do
    let p ← T.placeOf o.message
    let mu := take 64 (O.h (take 64 (O.h (T.terms.keyFor p)) ++ Nilas.formatted [] (o.salt ++ o.message)))
    let y := O.h (mu ++ w1Encode (T.entry p).w1)
    pure ⟨p, T.entry p, mu, take 64 y, sampleInBall (O.h (take 48 y))⟩

/-! ## A party -/

/-- The g ring elements at 23 bits a value from place a on, mod q. -/
def shareAt (x : Bytes) (a g : ℕ) : Vec g Fq := fun i => (field 23 (x.drop a) i : Fq)
/-- The party, the digest of its table, the stored bytes, and for each view the mark of each vote. -/
structure Holding where (me : ℕ) (tab bytes : Bytes) (first second : List Bytes)
/-- The bytes of a holding before its records. -/
def holdingHead (me : ℕ) (tab seed : Bytes) (keys : Vals) : Bytes := le 1 me ++ tab ++ seed ++ pack keys
/-- The place of the record of the view at place p. -/
def Table.recordAt (T : Table) (p : ℕ) : ℕ := 97 + T.s.shareLen * T.terms.count + T.s.recordLen * p
def load (T : Table) (x : Bytes) : Except Abort Holding :=
  if x.length ≠ T.recordAt T.terms.views ∨ x[0]! = 0 ∨ T.s.n < x[0]!.val then .error .Malformed
  else if cut x 1 64 ≠ T.tab then .error .Table
  else .ok ⟨x[0]!.val, T.tab, x, .replicate T.terms.views (zeros 64), .replicate T.terms.views (zeros 64)⟩
/-- The mark of a plain vote. No mark is 64 zeros. -/
def plain : Bytes := .replicate 64 255
/-- Sets the mark of a view, or passes if it is set to the same value. -/
def mark (marks : List Bytes) (p : ℕ) (v : Bytes) : Except Abort (List Bytes) :=
  if marks[p]! ≠ zeros 64 ∧ marks[p]! ≠ v then .error .Voted else .ok (marks.set p v)
/-- The first part plus the multipliers times the second and third, for three parts of n elements. -/
def mix (l : List F) (n : ℕ) (dig : Bytes) : List F :=
  (List.range n).map fun k => l[k]! + l[n + k]! * multiplier O dig 0 + l[2 * n + k]! * multiplier O dig 1
namespace Holding
variable (h : Holding) (T : Table)
def on : Except Abort Unit := if h.tab = T.tab then .ok () else .error .Table
/-- The rows and the columns of count polynomials of the view at place p, from number a on. -/
def parts (p a count : ℕ) : Except Abort (List F × List F) := do
  let rows ← readElems h.bytes (T.recordAt p + T.s.rowLen * a) ((T.s.f + 1) * count)
  let columns ← readElems h.bytes (T.recordAt p + T.s.rowLen * 4 + 26 * T.s.t * a) (T.s.t * count)
  pure (rows, columns)
/-- Check, spice, row and tags. -/
def ballot (lock : ℕ) (dig : Bytes) (row column : List F) : Bytes :=
  let sp := spice O (cut h.bytes 65 32) lock dig
  check O dig lock h.me (T.across column 0) ++ sp ++ encs row ++
    T.s.parties.flatMap fun j => tag O dig lock sp h.me j (T.across column j)
/-- Notes a plain notarize vote, or a plain finalize vote. A view outside the terms needs no mark. -/
def pass (view : ℕ) : Except Abort Holding := do
  h.on T
  match T.terms.place view with
  | .ok p => pure { h with first := ← mark h.first p plain }
  | .error _ => pure h
def passFinal (view : ℕ) : Except Abort Holding := do
  h.on T
  match T.terms.place view with
  | .ok p => pure { h with second := ← mark h.second p plain }
  | .error _ => pure h
/-- The notarize vote without its signature. To give the message is to approve it. -/
def notarize (M : Bytes) : Except Abort (Bytes × Holding) := do
  h.on T
  let p ← T.placeOf M
  let dig := digest O h.tab M
  let (rows, columns) ← h.parts T p 0 3
  let first ← mark h.first p dig
  pure (h.ballot O T 0 dig (mix O rows (T.s.f + 1) dig) (mix O columns T.s.t dig), { h with first })
/-- The share of the key of the view at place p, and the share of its nonce. -/
def keyShare (p : ℕ) : Vec T.s.groups Fq := shareAt h.bytes (97 + T.s.shareLen * (p / T.terms.span)) _
def nonceShare (p : ℕ) : Vec T.s.groups Fq := shareAt h.bytes (T.recordAt (p + 1) - T.s.shareLen) _
/-- The finalize vote, on a notarization that passed. To give the message is to consent to its finality. -/
def finalize (M : Bytes) (o : Opened) : Except Abort (Bytes × Holding) := do
  h.on T
  if o.message ≠ M then .error .Message else
  let ch ← o.challenge O T
  let (row, column) ← h.parts T ch.place 3 1
  let second ← mark h.second ch.place ch.mu
  let z := h.nonceShare T ch.place + scale ch.c (h.keyShare T ch.place)
  let r := pad O o.dig h.me (T.across column 0) T.s.width
  pure (h.ballot O T 1 o.dig row column ++ pack (List.ofFn fun i => r[i.val]! + z i), { h with second })
end Holding

/-! ## The card and the verifier -/

/-- The digest of a table with its terms. -/
structure Carded where (tab : Bytes) (terms : Terms)
/-- The body of a vouch. -/
def vouchBody (m : Members) (tab : Bytes) (τ : Terms) : Bytes := [13] ++ m.hash ++ tab ++ τ.bytes
/-- The head of a card, and the place of its list. -/
def readCard (s : Setting) (x : Bytes) : Except Abort (Carded × ℕ) := do
  let (τ, a) ← readTerms s x 64
  if τ.Expand then pure (⟨x.take 64, τ⟩, a) else .error .Malformed
def checkCard (s : Setting) (m : Members) (count : ℕ) (x : Bytes) : Except Abort Carded := do
  let (k, a) ← readCard s x
  if m.Check O s (vouchBody m k.tab k.terms) count (x.drop a) then pure k else .error .Signature
/-- The message repeats the note, its view lies in the terms, and the verifier V takes the signature on salt and message
under the key of that view. -/
def Carded.Takes (k : Carded) (V : Bytes → Bytes → Bytes → Prop) (M fin : Bytes) : Prop :=
  ∃ p, k.terms.viewOf M >>= k.terms.place = .ok p ∧ fin.length = 3357 ∧ V (k.terms.keyFor p) (fin.take 48 ++ M) (fin.drop 48)
/-- FIPS 204's Verify at ML-DSA-65 under the empty context, with the standard's hashes and loops cut at the bounds of the crate mldsa. -/
def Stock (pk M σ : Bytes) : Prop := Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used pk M σ [] = some (some true)

end Refine.Freshet.Spec
