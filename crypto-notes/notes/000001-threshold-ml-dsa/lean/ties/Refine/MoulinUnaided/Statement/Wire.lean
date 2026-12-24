import Moulin.Statement.Field
import Fips204.Statement.Keccak
/-! # Bytes on the wire

The model stops at values. This file and the next write the layer below it as specs/moulin-unaided.md words it (sections 2
and 3 and the appendix): packed vectors, parts, draws from streams, and the fields of a round. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin Classical

/-! ## Packed vectors -/
/-- Numbers of this many bits in a row, low end first, with zero bits up to a whole byte. -/
def pack (bits : ℕ) (l : List ℕ) : Bytes :=
  List.ofFn fun j : Fin ((l.length * bits + 7) / 8) => .ofNat 256 (Nat.ofDigits (2 ^ bits) l / 256 ^ j.val)
def unpack (bits count : ℕ) (y : Bytes) : List ℕ :=
  List.ofFn fun i : Fin count => Nat.ofDigits 256 (y.map Fin.val) / 2 ^ (bits * i.val) % 2 ^ bits
/-- The number x in w bytes, low end first. -/
def le (w x : ℕ) : Bytes := pack (8 * w) [x % 256 ^ w]
/-- The bits of a value modulo m: 44 for P and 23 for q. -/
def bitsOf (m : ℕ) : ℕ := Nat.clog 2 m
def packMod {m : ℕ} (v : List (ZMod m)) : Bytes := pack (bitsOf m) (v.map ZMod.val)
/-- All values modulo m that the bytes hold. -/
def readMod (m : ℕ) (y : Bytes) : List (ZMod m) := (unpack (bitsOf m) (8 * y.length / bitsOf m) y).map Nat.cast

/-- The form of a vector: count numbers of this many bits, each below the modulus unless that is 0. -/
structure Form where (count bits modulus : ℕ)
namespace Form
def mod (m count : ℕ) : Form := ⟨count, bitsOf m, m⟩
def bytes (count : ℕ) : Form := ⟨count, 8, 0⟩
def len (f : Form) : ℕ := (f.count * f.bits + 7) / 8
def read (f : Form) (y : Bytes) : List ℕ := unpack f.bits f.count y
/-- The bytes have the length, the zero padding and the ranges of the form. -/
def Holds (f : Form) (y : Bytes) : Prop := y = pack f.bits (f.read y) ∧ ∀ x ∈ f.read y, f.modulus = 0 ∨ x < f.modulus
/-- The form of a sum of n such vectors. A sum of integers has ⌈log₂ n⌉ more bits. -/
def summed (f : Form) (n : ℕ) : Form := { f with bits := f.bits + if f.modulus = 0 then Nat.clog 2 n else 0 }
end Form
def len (fs : List Form) : ℕ := (fs.map Form.len).sum
/-- Bytes cut into pieces of these lengths. -/
def cut : List ℕ → Bytes → List Bytes
  | [], _ => []
  | n :: ns, y => y.take n :: cut ns (y.drop n)
/-- The check of form, C3. -/
def Fits (fs : List Form) (y : Bytes) : Prop :=
  y.length = len fs ∧ List.Forall₂ Form.Holds fs (cut (fs.map Form.len) y)

/-! ## Parts, oracles and draws -/
/-- left_encode and encode_string of SP 800-185. -/
@[irreducible] def leftEncode (x : ℕ) : Bytes := Fips204.Keccak.leftEncode x
def encode (parts : List Bytes) : Bytes := parts.flatMap fun p => leftEncode (8 * p.length) ++ p
/-- The n parts, each under 2^61 bytes, that these bytes encode. -/
def decode (n : ℕ) (y : Bytes) : Option (List Bytes) :=
  if h : ∃ ps : List Bytes, ps.length = n ∧ encode ps = y ∧ ∀ p ∈ ps, p.length < 2 ^ 61 then some h.choose else none
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- A count in one byte, and then one byte for each number. -/
def counted (l : List ℕ) : Bytes := .ofNat 256 l.length :: l.map (.ofNat 256)
/-- The numbers of a counted list, if they rise. -/
def rising : Bytes → Option (List ℕ)
  | [] => none
  | n :: l => if n.val = l.length ∧ l.Pairwise (· < ·) then some (l.map Fin.val) else none

abbrev Stream := ℕ → Fin 256
/-- The first n bytes. -/
def Stream.first (s : Stream) (n : ℕ) : Bytes := List.ofFn fun i : Fin n => s i
/-- Hash, G and PRF, each on the purpose of its label and a list of parts. -/
structure Calls where
  (hash : Bytes → List Bytes → Dig) (g : Bytes → List Bytes → Stream) (prf : Bytes → Bytes → List Bytes → Stream)
/-- The name of a purpose as the code passes it. The label is moulin- and then this name. -/
def purpose (s : String) : Bytes := ascii ("u/" ++ s)
def Calls.digest (O : Calls) (s : String) (parts : List Bytes) : Bytes := List.ofFn (O.hash (purpose s) parts)
/-- Word i of a stream: the low bits of the i-th group of whole bytes. -/
def word (bits : ℕ) (s : Stream) (i : ℕ) : ℕ :=
  let w := (bits + 7) / 8; Nat.ofDigits 256 (List.ofFn fun b : Fin w => (s (w * i + b)).val) % 2 ^ bits
/-- The words below m among the first room words. -/
def kept (m room : ℕ) (s : Stream) : List ℕ := ((List.range room).map (word (bitsOf m) s)).filter (· < m)
/-- n uniform values modulo m by rejection, if 2n + 1024 words suffice. -/
def draw (m n : ℕ) (s : Stream) : Option (Fin n → ZMod m) :=
  if n ≤ (kept m (2 * n + 1024) s).length then some fun i => ((kept m (2 * n + 1024) s).getD i 0 : ℕ) else none
/-- The same for a pad, which is cut later and filled with zeros. -/
def filled (m n : ℕ) (s : Stream) : Fin n → ZMod m := fun i => ((kept m (max (2 * n) (2 ^ 22) + 1024) s).getD i 0 : ℕ)

/-! ## Parties and fields -/
inductive Side | signers | new | all
  deriving DecidableEq
/-- The indices of S, rising, and the number of new parties of a resharing. Places count from 0, S first. -/
structure Parties where (reshare : Bool) (signers : List ℕ) (new : ℕ)
namespace Parties
variable (ps : Parties)
def places : Side → List ℕ
  | .signers => List.range ps.signers.length
  | .new => List.range' ps.signers.length ps.new
  | .all => List.range (ps.signers.length + ps.new)
def others (s : Side) (j : ℕ) : List ℕ := (ps.places s).erase j
def IsNew (j : ℕ) : Prop := ps.signers.length ≤ j
/-- A party's number in two bytes. New party i has the number 128 + i. -/
def number (j : ℕ) : Bytes := le 2 (if ps.IsNew j then 128 + (j - ps.signers.length + 1) else ps.signers.getD j 0)
end Parties

/-- What the coordinator does with a field. The engine's products are summed and decoded into opened values and values
for each signer. -/
inductive Route | listed | summed | echo (name : Bytes) | handed | products (opened : ℕ) (held : List ℕ)
structure Field where (route : Route) (entry newEntry : List Form) (src dst : Side)
namespace Field
variable (f : Field) (ps : Parties) (j : ℕ)
/-- A field of values modulo P that S sends and the coordinator sums. -/
def values (count : ℕ) : Field := ⟨.summed, [.mod P count], [.mod P count], .signers, .signers⟩
def Lists : Prop := match f.route with | .listed | .echo _ => True | _ => False
def entryOf : List Form := if ps.IsNew j then f.newEntry else f.entry
/-- A new party reads only the fields that go to it. -/
def ReadBy : Prop := ¬ ps.IsNew j ∨ f.dst ≠ .signers
/-- The form of the field in the message of place j. -/
def sent : List Form :=
  if j ∈ ps.places f.src then match f.route with
    | .echo _ => f.entryOf ps j ++ [.bytes (32 * (ps.others f.dst j).length)]
    | .handed => (List.replicate (ps.others f.dst j).length (f.entryOf ps j)).flatten
    | _ => f.entryOf ps j
  else []
/-- Its form in the common part of the reply. -/
def common : List Form := match f.route with
  | .listed | .echo _ => (ps.places f.src).flatMap (f.entryOf ps)
  | .summed => f.entry.map (·.summed (ps.places f.src).length)
  | .handed => []
  | .products opened _ => [.mod P opened]
/-- Its form in the private part of the reply to place j. -/
def own : List Form :=
  if j ∈ ps.places f.dst then match f.route with
    | .listed | .summed => []
    | .echo _ => [.bytes (32 * (ps.others f.src j).length)]
    | .handed => (List.replicate (ps.others f.src j).length f.entry).flatten
    | .products _ held => [.mod P (held.getD j 0)]
  else []
end Field
/-- The group that sends in a round, and the group that takes its reply. -/
def senders : List Field → Side
  | [] => .signers
  | f :: fs => if ∀ g ∈ fs, g.src = f.src then f.src else .all
def readers (fs : List Field) : Side := if fs ≠ [] ∧ ∀ f ∈ fs, f.dst = .new then .new else .all
end Refine.MoulinUnaided.Wire
