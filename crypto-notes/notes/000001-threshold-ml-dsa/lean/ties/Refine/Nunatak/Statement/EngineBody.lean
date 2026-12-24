import Nunatak.Engine.Statement.Batch
import Refine.Nunatak.EngineField
import Nunatak.Engine.Statement.Check
import Rust.Std.Bytes
import Refine.Nunatak.Statement.Values
/-!
# The signers' bodies as bytes

A body of the signers' exchange (Nunatak.Engine.Body) travels as bytes, in the layout of engine.rs's write and read: a
flag, and if it is set the last point of the dealer's proof and the signer's final pair of it; the count of halves, then each
half as little-endian words of 64 coordinates; a flag and a coin with its tag; a flag and a level of the signer's proof; a flag
and the end's MAC. A half belongs to an opening, whose side fixes its words: the nonce side's openings come first, and only if
the plan has fresh nonces. A level's length is the count of the check at that level. The transcript of the exchange is the
digests of the dealer's proof followed by the plain bodies in the order in which they were sent. The MAC of a body is over the
transcript before it and the body; the end's MAC is over the same with the body's flag of the end set and no MAC.

The field of the checks is any Field₂ with an encoding of its elements as 32 bytes (the crate's GF(2^256)).
-/
noncomputable section
namespace Refine.Nunatak.Engine
open _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Common Rust
open _root_.Nunatak.Adder (Bit bit)

variable {F : Field₂} (enc : F.E → Bytes)

/-! ## Openings and halves -/

/-- The openings of the nonce side: 16 if the plan has fresh nonces, and none else. -/
def nonceOpenings (p : Plan) : ℕ := if 0 < p.fresh then Side.n .nonce - 3 else 0
/-- The side of opening o. -/
def sideAt (p : Plan) (o : ℕ) : Side := if o < nonceOpenings p then .nonce else .commit
/-- Words of 64 coordinates in one item of a side, and in a half of opening o. -/
def itemWords (s : Side) : ℕ := s.coords / 64
def halfWords (p : Plan) (o : ℕ) : ℕ := p.items (sideAt p o) * itemWords (sideAt p o)
/-- The value of word w of a half of opening o: bit b is coordinate 64 (w mod W) + b of item w / W. -/
def wordOf (p : Plan) (o : ℕ) (h : Opening .commit) (w : ℕ) : ℕ :=
  let s := sideAt p o
  ∑ b ∈ Finset.range 64, (h (toCap (w / itemWords s)) ⟨(64 * (w % itemWords s) + b) % 1536, Nat.mod_lt _ (by norm_num)⟩).val * 2 ^ b
/-- The half that words give: coordinates of the side's items, and zeros elsewhere. -/
def halfOf (p : Plan) (o : ℕ) (ws : List ℕ) : Opening .commit := fun k c =>
  let s := sideAt p o
  if k.val < p.items s ∧ c.val < s.coords then bit (ws.getD (k.val * itemWords s + c.val / 64) 0) (c.val % 64) else 0
/-- The bytes of a half. -/
def halfBytes (p : Plan) (o : ℕ) (h : Opening .commit) : Bytes :=
  (List.range (halfWords p o)).flatMap fun w => le 8 (wordOf p o h w)

/-! ## Bodies -/

/-- Where a body stands in its sender's run: halves sent before it, levels sent before it, and the count of values of each
level of the sender's proof. -/
structure At where (halves levels : ℕ) (count : ℕ → ℕ)
def flag (b : Bool) : Bytes := [if b then 1 else 0]
/-- Bit strings as bytes, bit 8 j + b in bit b of byte j. -/
def bitBytes {n : ℕ} (x : Fin (8 * n) → ZMod 2) : Bytes :=
  List.ofFn fun j : Fin n => .ofNat 256 (∑ b : Fin 8, (x ⟨8 * j.val + b.val, by omega⟩).val * 2 ^ b.val)
def b32Bytes (x : B32) : Bytes := bitBytes (n := 32) x
/-- The plain bytes of a body, with its end's MAC when it has one. -/
def bodyBytes (p : Plan) (a : At) (b : Body F) : Bytes :=
  flag b.first.isSome ++ (b.first.elim [] fun x => enc x.1 ++ enc x.2.1 ++ enc x.2.2) ++
  [.ofNat 256 b.halves.length] ++ (b.halves.zipIdx.flatMap fun h => halfBytes p (a.halves + h.2) h.1) ++
  flag b.coin.isSome ++ (b.coin.elim [] fun x => enc x.1 ++ enc x.2) ++
  flag b.level.isSome ++ (b.level.elim [] fun v => (List.range (a.count a.levels)).flatMap fun i => enc (Check.Field.vals F v i)) ++
  flag b.fin.isSome ++ (b.fin.elim [] b32Bytes)
/-- Where the next body stands after a body. -/
def At.next (a : At) (b : Body F) : At := ⟨a.halves + b.halves.length, a.levels + (if b.level.isSome then 1 else 0), a.count⟩

/-! ## The transcript and the MACs of the exchange -/

def b64Bytes (x : B64) : Bytes := bitBytes (n := 64) x
/-- The bytes of a transcript: the digests, then the bodies in order, E₁'s first. Each signer's bodies stand at their own
places: the sender of each body is known from the order, E₁ sending first. -/
def transcriptBytes (p : Plan) (c₁ c₂ : ℕ → ℕ) (T : List B64 × List (Body F)) : Bytes :=
  T.1.flatMap b64Bytes ++ (T.2.zipIdx.foldl (fun (acc : Bytes × At × At) x =>
    if x.2 % 2 = 0 then (acc.1 ++ bodyBytes enc p acc.2.1 x.1, acc.2.1.next x.1, acc.2.2)
    else (acc.1 ++ bodyBytes enc p acc.2.2 x.1, acc.2.1, acc.2.2.next x.1)) ([], ⟨0, 0, c₁⟩, ⟨0, 0, c₂⟩)).1
/-- The label of a purpose for signer i: nunatak/PURPOSE-first or -second. -/
def labelOf (purpose : String) (i : Signer) : Bytes :=
  (("nunatak/" ++ purpose ++ if i = 0 then "-first" else "-second").toList.map fun ch => .ofNat 256 ch.toNat)
/-- The label and the data of the MAC of a body b and of an end, as the crate forms them: the transcript and the body, and for
an end the same with the last byte set. There b is the body before its end, so its last byte is the flag of the end. -/
def exchangeMacInput (p : Plan) (c₁ c₂ : ℕ → ℕ) (i : Signer) (T : List B64 × List (Body F)) (b : Body F) (fin : Bool) :
    Bytes × Bytes :=
  let plain := transcriptBytes enc p c₁ c₂ (T.1, T.2 ++ [b])
  if fin then (labelOf "end" i, plain.dropLast ++ [1]) else (labelOf "body" i, plain)

/-! ## Reading a body -/

/-- A reader of bytes from the front, which may abort. -/
abbrev Reader := StateT Bytes (Except nunatak.Abort)
/-- The next n bytes, or Malformed. -/
def cut (n : ℕ) : Reader Bytes := fun x => if x.length < n then .error .Malformed else .ok (x.take n, x.drop n)
/-- A flag: a byte that is 0 or 1, else Malformed. -/
def flagged : Reader Bool := do
  let x ← cut 1
  if x = [0] then pure false else if x = [1] then pure true else throw .Malformed
/-- An element of GF(2^256) from its 32 bytes. -/
def element : Reader GF := (fieldAt · 0) <$> cut 32
/-- A part that a flag announces. -/
def optional {α : Type} (r : Reader α) : Reader (Option α) := do if ← flagged then some <$> r else pure none
/-- The half of opening o that bytes give, in words of 8 bytes. -/
def halfFrom (p : Plan) (o : ℕ) (x : Bytes) : Opening .commit :=
  halfOf p o ((List.range (halfWords p o)).map fun w => number ((x.drop (8 * w)).take 8))
/-- The values of a level that bytes give: count elements, and zeros after them. -/
def levelAt (count : ℕ) (x : Bytes) : LevelVals gfField := fun i => if i.val < count then fieldAt x (32 * i.val) else 0
/-- The bits of 32 bytes. -/
def b32At (x : Bytes) : B32 := fun i => ((x.getD (i.val / 8) 0).val / 2 ^ (i.val % 8) % 2 : ℕ)
/-- The reader of a body at a place of the sender's run. -/
def bodyReader (p : Plan) (a : At) : Reader (Body gfField) := do
  let first ← optional do pure (← element, ← element, ← element)
  let count ← cut 1
  let halves ← (List.range (number count)).mapM fun i => halfFrom p (a.halves + i) <$> cut (8 * halfWords p (a.halves + i))
  let coin ← optional do pure (← element, ← element)
  let level ← optional (levelAt (a.count a.levels) <$> cut (32 * a.count a.levels))
  let fin ← optional (b32At <$> cut 32)
  pure ⟨first, halves, coin, level, fin⟩
/-- The body that bytes name at a place of the sender's run, if they name one: the inverse of bodyBytes. -/
def bodyAt (p : Plan) (a : At) (x : Bytes) : Option (Body gfField) :=
  match bodyReader p a x with | .ok (b, []) => some b | _ => none
/-- A body in normal form at its place: under 256 halves, each zero outside the items and coordinates of its side, and a level
zero past its count. -/
def Normal (p : Plan) (a : At) (b : Body F) : Prop := b.halves.length < 256 ∧
  (∀ i, ∀ h ∈ b.halves[i]?, ∀ k c, ¬ (k.val < p.items (sideAt p (a.halves + i)) ∧ c.val < (sideAt p (a.halves + i)).coords) →
    h k c = 0) ∧ ∀ v ∈ b.level, ∀ i : Fin 128, a.count a.levels ≤ i.val → v i = 0
/-- Bodies in turn, each normal at its place: a for the first sender, a' for the other. -/
def InTurn (p : Plan) : At → At → List (Body F) → Prop
  | _, _, [] => True
  | a, a', b :: bs => Normal p a b ∧ InTurn p a' (a.next b) bs

/-- The crate's bytes of an element of GF(2^256): its 256 bits, low byte first. -/
abbrev gfEnc : gfField.E → Bytes := fun x => fieldBytes x
/-- **The byte form of bodies.** For a plan of at most 64 items a side and levels of at most 128 values, bodyAt reads back the
bytes of each normal body, the bodies that it reads are normal and have those bytes, and the length of a body's bytes follows
from which parts it holds and how many halves. -/
def Codes : Prop := ∀ (p : Plan) (a : At), p.fresh ≤ cap → p.attempts.length ≤ cap → a.count a.levels ≤ 128 →
  (∀ b, Normal p a b → bodyAt p a (bodyBytes gfEnc p a b) = some b) ∧
  (∀ x, ∀ b ∈ bodyAt p a x, Normal p a b ∧ bodyBytes gfEnc p a b = x) ∧
  ∀ b b' : Body gfField, b.first.isSome = b'.first.isSome → b.halves.length = b'.halves.length →
    b.coin.isSome = b'.coin.isSome → b.level.isSome = b'.level.isSome → b.fin.isSome = b'.fin.isSome →
    (bodyBytes gfEnc p a b).length = (bodyBytes gfEnc p a b').length

end Refine.Nunatak.Engine
