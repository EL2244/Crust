import Refine.SeedEngine.Statement.Rings
import Refine.Mldsa.Abs
/-! # Byte forms, hashes and draws

Section 1 of specs/seed-engine.md, continued. The hashes are the real cSHAKE256 and KMACXOF256. -/
noncomputable section
namespace Refine.SeedEngine
open Common (Bytes)
open Rust (le number)
open Fips204.Keccak (cshake256 kmacXof256)
open Refine.Mldsa (read)

/-! ## Byte forms -/
/-- Values of w bits, packed with the first one in the lowest bits. Zeros fill the last byte. -/
def pack (w : ℕ) (values : List ℕ) : Bytes := le ((values.length * w + 7) / 8) (Nat.ofDigits (2 ^ w) values)
/-- The count values of w bits in the lowest bits of n. -/
def split (w count n : ℕ) : List ℕ := (List.range count).map fun i => n / 2 ^ (w * i) % 2 ^ w
/-- The values that the bytes hold, unless they have another length or a fill bit is set. -/
def unpack (w count : ℕ) (b : Bytes) : Option (List ℕ) :=
  if b.length = (count * w + 7) / 8 ∧ number b < 2 ^ (w * count) then some (split w count (number b)) else none
/-- The same for count bits, as one number. -/
def unpackBits (count : ℕ) (b : Bytes) : Option ℕ :=
  if b.length = (count + 7) / 8 ∧ number b < 2 ^ count then some (number b) else none
/-- The same for residues, which must lie under q. -/
def unpackQ (count : ℕ) (b : Bytes) : Option (List ℕ) := (unpack 23 count b).filter fun l => ∀ x ∈ l, x < q
/-- The element of K with the bits of some bytes, and the 32 bytes of an element. -/
def kOf (b : Bytes) : K := digits gen (number b)
def kBytes (y : K) : Bytes := le 32 (Classical.epsilon fun n => n < 2 ^ 256 ∧ digits gen n = y)
/-- The element of F with these coefficients, lowest first. -/
def fOf (l : List ℕ) : F := (l.mapIdx fun i (x : ℕ) => (x : F) * genF ^ i).sum
/-- The eleven coefficients of an element of F. -/
def fCoeffs (y : F) : List ℕ := Classical.epsilon fun l => l.length = 11 ∧ (∀ x ∈ l, x < q) ∧ fOf l = y
/-- The 32 bytes of an element of F. -/
def fBytes (y : F) : Bytes := pack 23 (fCoeffs y)
/-- Residues, or the coefficients of elements of F with 32 bytes for each eleven. -/
def packRing (whole : Bool) (l : List ℕ) : Bytes :=
  if whole then (List.range (l.length / 11)).flatMap fun i => pack 23 ((l.drop (11 * i)).take 11) else pack 23 l
def unpackRing (whole : Bool) (count : ℕ) (b : Bytes) : Option (List ℕ) :=
  if whole then
    if b.length = 32 * count then ((List.range count).mapM fun i => unpackQ 11 ((b.drop (32 * i)).take 32)).map List.flatten else none
  else unpackQ count b

/-! ## Hashes -/
/-- An endless string of bytes. -/
abbrev Tape := ℕ → Fin 256
/-- The bytes of a label. -/
def text (s : String) : Bytes := (s.toList.flatMap String.utf8EncodeChar).map fun b => ⟨b.toNat, b.toNat_lt⟩
/-- H'(label; x). -/
def oracle (label : String) (x : Bytes) : Tape := cshake256 (text label) x
/-- A digest is the first 64 bytes. -/
def digest (label : String) (x : Bytes) : Bytes := read (oracle label x) 0 64
/-- A string that ends with its digest. The digest has no key: it stops damage but for collisions, and no writer on the link. -/
def ended (label : String) (x : Bytes) : Bytes := x ++ digest label x
/-- F(k; label; x). -/
def prf (k : Bytes) (label : String) (x : Bytes) : Tape := kmacXof256 k x (text label)
/-- A MAC or a key is the first 32 bytes. -/
def short (k : Bytes) (label : String) (x : Bytes) : Bytes := read (prf k label x) 0 32
/-- The sum of two strings of one length, byte by byte. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (fun x y => .ofNat 256 (x.val ^^^ y.val)) a b

/-! ## BelowQ -/
/-- The low 23 bits of the three bytes from place i on. -/
def triple (t : Tape) (i : ℕ) : ℕ := number (read t i 3) % 2 ^ 23
/-- BelowQ from place i on: the value and the next place, if a string under q follows. -/
def belowQ (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  open Classical in
  if h : ∃ k, triple t (i + 3 * k) < q then some (triple t (i + 3 * Nat.find h), i + 3 * Nat.find h + 3) else none
/-- n values in turn. -/
def manyBelowQ (t : Tape) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (belowQ t i).bind fun a => (manyBelowQ t n a.2).map fun b => (a.1 :: b.1, b.2)

end Refine.SeedEngine
