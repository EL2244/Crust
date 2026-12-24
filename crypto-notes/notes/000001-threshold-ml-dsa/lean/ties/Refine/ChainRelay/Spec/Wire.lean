import Aeneas
import Mathlib.Data.Nat.Digits.Defs
/-!
# The relay's messages and layouts

Sections 1 and 2 of specs/certificate-relay.md, on lists of bytes and natural numbers.
-/
namespace Refine.ChainRelay.Spec
open Aeneas.Std

abbrev Bytes := List U8

/-- The byte of value x mod 256. -/
def byte (x : ℕ) : U8 := ⟨BitVec.ofNat 8 x⟩
def ascii (s : String) : Bytes := s.toList.map fun c => byte c.toNat
/-- The k low bytes of x, the most significant first. -/
def be (k x : ℕ) : Bytes := (List.range k).reverse.map fun i => byte (x / 256 ^ i)
/-- The number that the bytes give, the most significant first. -/
def number (l : Bytes) : ℕ := l.foldl (fun a b => 256 * a + b.val) 0
/-- The byte at place i, or zero past the end. -/
def at? (l : Bytes) (i : ℕ) : ℕ := (l[i]?.map (·.val)).getD 0

inductive Kind | notarize | nullify | finalize
  deriving DecidableEq
def Kind.rank : Kind → ℕ
  | .notarize => 0
  | .nullify => 1
  | .finalize => 2

structure Slot where
  view : ℕ
  kind : Kind
  deriving DecidableEq
/-- A slot covers itself, and a finalization covers every slot of its view and below. -/
def Slot.covers (a b : Slot) : Bool := a = b ∨ (a.kind = .finalize ∧ b.view ≤ a.view)
/-- Slots are ordered by view, then by kind. -/
def Slot.below (a b : Slot) : Bool := a.view < b.view ∨ (a.view = b.view ∧ a.kind.rank < b.kind.rank)

/-- The front of a vote or certificate, with the number of its bytes. -/
structure Subject where
  epoch : ℕ
  slot : Slot
  len : ℕ
  deriving DecidableEq

/-- A number in base 128, the lowest digit first, where each byte but the last has its top bit set. It takes ten
bytes at most, has no needless last byte, and fits 64 bits. The result holds the place after it. -/
def readVarint (l : Bytes) (i : ℕ) : Option (ℕ × ℕ) := do
  let rest := (l.drop i).take 10
  let last ← rest.findIdx? (·.val < 128)
  if (0 < last ∧ at? rest last = 0) ∨ (last = 9 ∧ 1 < at? rest last) then none
  else some (Nat.ofDigits 128 ((rest.take (last + 1)).map (·.val % 128)), i + last + 1)

def writeVarint (x : ℕ) : Bytes := if x < 128 then [byte x] else byte (x % 128 + 128) :: writeVarint (x / 128)

/-- Kind, epoch, view and, but for a nullification, the parent's view and a digest of payload bytes. -/
def readSubject (l : Bytes) (payload : ℕ) : Option Subject := do
  let kind ← match (← l.head?).val with
    | 0 => some Kind.notarize
    | 1 => some .nullify
    | 2 => some .finalize
    | _ => none
  let (epoch, i) ← readVarint l 1
  let (view, j) ← readVarint l i
  let len ← if kind = .nullify then some j else (readVarint l j).map (·.2 + payload)
  if len ≤ l.length then some ⟨epoch, ⟨view, kind⟩, len⟩ else none

/-- Bit j is bit j mod 8 of byte j / 8, and unused bits are zero. -/
def writeBits (bits : List Bool) : Bytes :=
  (List.range ((bits.length + 7) / 8)).map fun k => byte (Nat.ofDigits 2 (((bits.drop (8 * k)).take 8).map Bool.toNat))

def readBits (l : Bytes) (n : ℕ) : Option (List Bool) :=
  if l.length < (n + 7) / 8 ∨ (0 < n % 8 ∧ at? l (n / 8) / 2 ^ (n % 8) ≠ 0) then none
  else some ((List.range n).map fun j => (at? l (j / 8)).testBit (j % 8))

inductive Message
  | announce (subject frame digest : Bytes)
  | ask (digest salt held : Bytes)
  | fill (digest parts : Bytes)
  | refuse (digest : Bytes)
  deriving DecidableEq

def isRelay (l : Bytes) : Bool := l ≠ [] ∧ 0x80 ≤ at? l 0 ∧ at? l 0 ≤ 0x83

def Message.encode : Message → Bytes
  | .announce subject frame digest => byte 0x80 :: digest ++ subject ++ frame
  | .ask digest salt held => byte 0x81 :: digest ++ salt ++ held
  | .fill digest parts => byte 0x82 :: digest ++ parts
  | .refuse digest => byte 0x83 :: digest

/-- A message whose digests have size bytes. -/
def Message.decode (l : Bytes) (size payload : ℕ) : Option Message :=
  let digest := (l.drop 1).take size
  let rest := l.drop (1 + size)
  if l.length ≤ size then none
  else if at? l 0 = 0x80 then (readSubject rest payload).map fun s => .announce (rest.take s.len) (rest.drop s.len) digest
  else if at? l 0 = 0x81 ∧ 16 ≤ rest.length then some (.ask digest (rest.take 16) (rest.drop 16))
  else if at? l 0 = 0x82 then some (.fill digest rest)
  else if at? l 0 = 0x83 ∧ rest = [] then some (.refuse digest)
  else none

/-- A body is the first head bytes of the frame, then one part for each signer, then the last tail bytes of the
frame. -/
structure Shape where
  signers : List ℕ
  part : ℕ
  head : ℕ
  tail : ℕ
  deriving DecidableEq

/-- A scheme's encoding for one committee. arrange and restore give none on a refusal, some none if the bytes stay
as they are, and else the bytes in the other order. -/
structure Layout where
  arrange : Bytes → Option (Option Bytes)
  restore : Bytes → Option (Option Bytes)
  frame : Bytes → Option Bytes
  shape : Bytes → Option Shape
  part : Bytes → Option Bytes

/-- A shape that fits its frame and names a body of bounded length. -/
def Shape.Fits (sh : Shape) (frame : Bytes) : Prop :=
  1 ≤ sh.signers.length ∧ sh.signers.length ≤ 2 ^ 17 ∧ sh.part < 2 ^ 32 ∧ sh.head ≤ frame.length ∧
    sh.tail ≤ frame.length

/-- The layout as a relay among n validators reads it: a shape counts as none if it has no part, head or tail beyond the
frame, more than n + 1 parts, or parts of 2^32 bytes or more. -/
def Layout.tested (ly : Layout) (n : ℕ) : Layout :=
  { ly with shape := fun f => (ly.shape f).filter fun sh => sh.signers ≠ [] ∧ sh.head ≤ f.length ∧ sh.tail ≤ f.length ∧
      sh.signers.length ≤ n + 1 ∧ sh.part < 2 ^ 32 }

/-- What the relay asks of a layout as it reads it: shapes fit, and lengths stay bounded. -/
structure Layout.Sane (ly : Layout) : Prop where
  arrange : ∀ b a, ly.arrange b = some (some a) → b.length < 2 ^ 32 → a.length ≤ 2 ^ 40
  restore : ∀ a b, ly.restore a = some (some b) → a.length ≤ 2 ^ 50 → b.length ≤ 2 ^ 60
  frame : ∀ b f, ly.frame b = some f → b.length ≤ 2 ^ 40 → f.length ≤ 2 ^ 40
  shape : ∀ f sh, ly.shape f = some sh → sh.Fits f
  part : ∀ s p, ly.part s = some p → p.length ≤ s.length

/-- Lists: before bytes, n in width bytes, a bitmap, up to five bytes, the parts, and after bytes. -/
structure Lists where
  before : ℕ
  width : ℕ
  after : ℕ
  part : ℕ
  offset : ℕ

/-- The signers in the bitmap, a quorum or more, and the place after it. -/
def Lists.signers (x : Lists) (n : ℕ) (l : Bytes) : Option (List ℕ × ℕ) := do
  guard (x.before + x.width ≤ l.length ∧ (l.drop x.before).take x.width = be x.width n)
  let bits ← readBits (l.drop (x.before + x.width)) n
  let signers := (List.range n).filter fun j => bits.getD j false
  if n - (n - 1) / 3 ≤ signers.length then some (signers, x.before + x.width + (n + 7) / 8) else none

def Lists.layout (x : Lists) (n : ℕ) : Layout where
  arrange _ := some none
  restore _ := some none
  frame body := do
    let (signers, _) ← x.signers n body
    guard (x.after + signers.length * x.part ≤ body.length)
    some (body.take (body.length - x.after - signers.length * x.part) ++ body.drop (body.length - x.after))
  shape frame := do
    let (signers, stop) ← x.signers n frame
    guard (stop + x.after ≤ frame.length ∧ frame.length ≤ stop + 5 + x.after)
    some ⟨signers, x.part, frame.length - x.after, x.after⟩
  part signature :=
    if x.offset + x.part ≤ signature.length ∧ signature.length ≤ x.offset + x.part + 256
    then some ((signature.drop x.offset).take x.part) else none

/-- A certificate of at most `most` bytes as one part, under an index that no vote bears. -/
def whole (most : ℕ) : Layout where
  arrange _ := some none
  restore _ := some none
  frame body := if body.length < 2 ^ 32 then some (be 4 body.length) else none
  shape frame := if frame.length = 4 ∧ number frame ≤ most then some ⟨[2 ^ 32 - 1], number frame, 0, 0⟩ else none
  part _ := none

end Refine.ChainRelay.Spec
