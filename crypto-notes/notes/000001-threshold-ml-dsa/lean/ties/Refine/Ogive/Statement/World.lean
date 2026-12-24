import Refine.AllLive.Statement.Coordinator
import Refine.Gauss.Statement
import Refine.Rime.Statement.Outside
/-! # A chain on pairs: hashes, encodings, rows and places

The files of this folder write specs/ogive.md as functions on bytes and integers, in the order and in the names of that
text. Where the text names no kind of refusal or no order of tests, they are those of the code. This file holds sections 2 and 3
and the terms of a description. Parties are numbered from 1, places from 0, and a set of parties is the number with bit i - 1 for
party i. Integers are exact, and division rounds down. -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)

/-- Why a step refuses. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | refused | keyCheck deriving DecidableEq
abbrev Step := Except Why
def need (p : Prop) (w : Why) : Step Unit := if p then .ok () else .error w
/-- The value, or a refusal for the reason w. -/
def must {α : Type} (w : Why) : Option α → Step α | some x => .ok x | none => .error w
/-- A failed test on signed values names the first party of the list that fails it. -/
def blame (l : List ℕ) (passes : ℕ → Prop) : Step Unit :=
  match l.find? (¬ passes ·) with | some j => .error (.party j) | none => .ok ()

/-! ## Hashes and outside calls -/
abbrev Stream := ℕ → Fin 256
inductive Form | three | pairs | slots deriving DecidableEq
/-- The hash of framed inputs, Rime's F with ML-DSA-87 and ML-KEM-1024, and the stream of the weights of a pool's check. The
hashes of FIPS 204 are SHAKE itself. -/
structure Fns where (h : Bytes → Stream) (rime : Rime.Tie.Fns) (weights : Bytes → Bytes → Stream)
def Form.head : Form → String | three => "ogive/three/" | pairs => "ogive/pairs/" | slots => "ogive/slots/"
namespace Fns
variable (φ : Fns)
/-- The stream of H(tag, parts) in a form, and its first size bytes. -/
def flow (form : Form) (tag : String) (parts : List Bytes) : Stream := φ.h (Rime.Encoding.frame (form.head ++ tag) parts)
def H (form : Form) (tag : String) (parts : List Bytes) (size := 64) : Bytes := read (φ.flow form tag parts) 0 size
/-- HK, the hash of key generation's frame. -/
def HK (tag : String) (parts : List Bytes) (size := 64) : Bytes := read (φ.h (Rime.Encoding.frame ("rime/keygen/" ++ tag) parts)) 0 size
/-- Block number counter of F, and its first size bytes. -/
def block (key : Bytes) (purpose counter : ℕ) (label : Bytes) : Rime.Block := φ.rime.F (fix 32 key) purpose counter (fix 64 label)
def F (key : Bytes) (purpose counter : ℕ) (label : Bytes) (size : ℕ) : Bytes := (List.ofFn (φ.block key purpose counter label)).take size
end Fns
/-- The purposes of F. -/
abbrev ID := 1
abbrev TAG := 4
abbrev PIECE := 7
abbrev POOL := 17
abbrev GATE := 18
abbrev SEAL := 19
abbrev LINK := 20
/-- The hash of FIPS 204. Each claim on the code takes SHAKE256 itself, and a game may put a table in its place. -/
class Shake where h : Bytes → Stream
instance (priority := low) Shake.standard : Shake := ⟨Fips204.Keccak.shake256⟩
/-- The first 256 bytes of this hash, from which steering reads hashes and challenges, and mu of FIPS 204. -/
def fips [Shake] (y : Bytes) : Out := fun i => Shake.h y i.val
def muOf [Shake] (tr ctx msg : Bytes) : Bytes := read (Shake.h (tr ++ Rime.format ctx msg)) 0 64

/-! ## Encodings -/
/-- The integer in the n bytes from place a on. -/
def num (b : Bytes) (a n : ℕ) : ℕ := number (part b a n)
def zeros (n : ℕ) : Bytes := List.replicate n 0
/-- The xor of two strings of one length. -/
def xor (a b : Bytes) : Bytes := List.zipWith (fun x y => .ofNat 256 (x.val ^^^ y.val)) a b
/-- Bit e of a string of bits, and the value in the w bits from bit a on. -/
def bitAt (b : Bytes) (e : ℕ) : Bool := (b.getD (e / 8) 0).val.testBit (e % 8)
def field (b : Bytes) (a w : ℕ) : ℕ := ∑ e ∈ range w, if bitAt b (a + e) then 2 ^ e else 0
/-- The w low bits of x, and the string of a list of bits, with zeros in the unused bits of the last byte. -/
def lowBits (w x : ℕ) : List Bool := (List.range w).map x.testBit
def bitString (l : List Bool) : Bytes :=
  (List.range ((l.length + 7) / 8)).map fun m => .ofNat 256 (∑ e ∈ range 8, if l.getD (8 * m + e) false then 2 ^ e else 0)
/-- pack: values at w bits each. -/
def pack (w : ℕ) (v : List ℕ) : Bytes := bitString (v.flatMap (lowBits w))
/-- b has the length of n bits, and its unused bits are zero. -/
def HoldsBits (b : Bytes) (n : ℕ) : Prop := b.length = (n + 7) / 8 ∧ ∀ e, n ≤ e → bitAt b e = false
/-- The first n words of a stream. -/
def words (x : Stream) (n : ℕ) : List ℕ := (List.range n).map fun m => number (read x (8 * m) 8)
/-- The name of a pool or a list. -/
def nameOf (d : Bytes) : Bytes := d.take 16
/-- Entry p of a vector mod q, from 0 on and below q. -/
def entry {n : ℕ} (v : Vec n Fq) (p : ℕ) : ℕ := if h : p < n * 256 then (v ⟨p, h⟩).val else 0

/-! ## Rows (section 3) -/
/-- n is 0 on the rows of two pairs, vp1 and vp2 are 0 for stock pieces, and L is 0 on cells. -/
structure Row where (number n vp1 vp2 V hid L g bits a bnd level lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ) deriving DecidableEq
def Row.ofThree (number n vp1 vp2 V hid L g bits a bnd level : ℕ) : Row :=
  ⟨number, n, vp1, vp2, V * 10 ^ 5, hid, L, g, bits, a, bnd, level, 0, 0, 0, 0, 0⟩
def Row.ofPairs (number vp1 vp2 V hid L lnMZ nom tilt off nb : ℕ) : Row :=
  ⟨number, 0, vp1, vp2, V * 10 ^ 5, hid, L, 0, 0, 0, 0, 0, lnMZ * 10 ^ 6, nom * 10 ^ 3, tilt, -off, nb⟩
/-- Tables 1 and 2. -/
def rows : List Row :=
  [.ofThree 1 3 0 0 1296 20000 0 3 6 2 781 1303, .ofThree 2 4 0 0 1296 20000 0 3 6 2 832 1381,
   .ofThree 3 5 0 0 1296 20000 0 3 6 2 877 1450, .ofThree 4 3 13994 571 1230 19500 0 4 7 2 566 919,
   .ofThree 5 4 13994 571 1296 20000 0 3 6 2 585 1005, .ofThree 6 5 13994 571 1296 20000 0 3 6 2 616 1052,
   .ofThree 7 3 0 0 1333 20000 32 3 6 2 769 1284, .ofThree 8 4 0 0 1333 20000 32 3 6 2 820 1362,
   .ofThree 9 5 0 0 1333 20000 32 3 6 2 864 1430, .ofThree 10 3 13994 571 1268 19500 32 4 7 2 558 907,
   .ofThree 11 4 13994 571 1268 19500 32 3 6 2 592 1015, .ofThree 12 5 13994 571 1268 19500 32 3 6 2 623 1062,
   .ofPairs 13 0 0 2228 21372 0 6652 18950 32 32711544669 5, .ofPairs 14 14689 557 2100 20765 0 4565 8840 36 40888982674 6,
   .ofPairs 15 0 0 2228 21109 22 6652 18950 32 32711544669 5, .ofPairs 16 14689 557 2100 20494 24 4565 8840 36 40888982674 6]
namespace Row
def find (k : ℕ) : Option Row := rows.find? (·.number = k)
variable (ρ : Row)
/-- The modulus m of committed values, the size G of the circle, and lo. -/
def m : ℕ := if ρ.L = 0 then 1024 else 16 * ρ.L
def G : ℕ := 2 ^ ρ.bits
def lo : ℕ := 2 ^ ρ.g * ρ.a
end Row

/-! ## Sets, terms, places and groups -/
def has (S i : ℕ) : Prop := 1 ≤ i ∧ i ≤ 16 ∧ S.testBit (i - 1)
/-- The members in rising order, and their number. -/
def members (S : ℕ) : List ℕ := (List.range' 1 16).filter (has S ·)
def size (S : ℕ) : ℕ := (members S).length
def single (i : ℕ) : ℕ := 2 ^ (i - 1)
/-- S lies in 1 to N. -/
def Within (S N : ℕ) : Prop := S < 2 ^ N
/-- What the head of a description fixes. -/
structure Terms where (form : Form) (row : Row) (T N team : ℕ)
namespace Terms
variable (τ : Terms)
def parties : List ℕ := List.range' 1 τ.N
/-- The parties outside the team. -/
def other : ℕ := (2 ^ τ.N - 1) ^^^ τ.team
/-- The tests of (V1) on the head. -/
def Fit : Prop := τ.row ∈ rows ∧
  if τ.form = .three then τ.row.n ≠ 0 ∧ τ.N = τ.row.n ∧ 2 ≤ τ.T ∧ τ.T ≤ 3 ∧ τ.team = 0
  else τ.row.n = 0 ∧ 4 ≤ τ.N ∧ τ.N ≤ 16 ∧ 2 ≤ τ.T ∧ τ.T ≤ 4 ∧ Within τ.team τ.N ∧ has τ.team 1 ∧ 2 ≤ size τ.team ∧ 2 ≤ size τ.other
/-- The blocks in increasing order, and those whose pieces party i holds and deals. -/
def blocks : List ℕ := if τ.form = .three then τ.parties.map single else [min τ.team τ.other, max τ.team τ.other]
def held (i : ℕ) : List ℕ := τ.blocks.filter (¬ has · i)
/-- The number of places. -/
def width : ℕ := if τ.form = .three then 3 else 4
/-- S can take part: three parties, or two of each team. -/
def Serves (S : ℕ) : Prop := Within S τ.N ∧ size S = τ.width ∧ (τ.form = .three ∨ size (S &&& τ.team) = 2)
/-- The parties of S by place. -/
def places (S : ℕ) : List ℕ :=
  if τ.form = .three then members S else (members S).filter (has τ.team ·) ++ (members S).filter (¬ has τ.team ·)
end Terms
/-- The dealer of the piece of a block is the least party outside it. -/
def dealer (U : ℕ) : ℕ := sInf {i | 1 ≤ i ∧ ¬ has U i}
def Terms.dealt (τ : Terms) (i : ℕ) : List ℕ := τ.blocks.filter (dealer · = i)
/-- The places that share a group with place p, in increasing order. -/
def partners (form : Form) (p : ℕ) : List ℕ :=
  if form = .three then [min ((p + 1) % 3) ((p + 2) % 3), max ((p + 1) % 3) ((p + 2) % 3)] else [p ^^^ 1]
/-- A group in a pool, with its key k_G. -/
structure Link where (form : Form) (key pid : Bytes) (set : ℕ)
instance : Inhabited Link := ⟨⟨.three, [], [], 0⟩⟩
/-- Stream(G, tag, parts), and its first n bytes. -/
def Link.flow (φ : Fns) (G : Link) (tag : String) (parts : List Bytes) : Stream :=
  φ.flow G.form tag ([G.key, G.pid, le 2 G.set] ++ parts)
def Link.H (φ : Fns) (G : Link) (tag : String) (parts : List Bytes) (n : ℕ) : Bytes := read (G.flow φ tag parts) 0 n
end Refine.Ogive
