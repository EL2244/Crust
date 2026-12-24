import Refine.AllLive.Statement.Reads
import Refine.RimeWider.Statement.Tables
import Rime.Model.Protocol
/-! # Rime on a ramp and with group estimates: hashes, encodings, rows and sets

The files World, Shares, Session, Coordinator, Keys and Named write specs/rime-wider.md as functions on bytes and integers, in the order
and in the names of that file. Where it names no kind of refusal or no order of tests, they are those of the code. This file holds its sections 2 and 3 and the sets of section 4.
Vectors, the sampler, Steer and Rime's own test are those of the models of Rime and of the all-live signer. Parties are numbered
from 1, and places and attempts from 0. Integers are exact, and division rounds down. -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open AllLive.Tie (Stream first unpackAt)

/-- Why a step refuses. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | check | refused
def need (p : Prop) (w : Why) : Except Why Unit := if p then .ok () else .error w
/-- The value, or a refusal for the reason w. -/
def must {α : Type} (w : Why) : Option α → Except Why α | some x => .ok x | none => .error w
/-- A failed test names the first party of the list that fails it. -/
def blame (l : List ℕ) (passes : ℕ → Prop) : Except Why Unit :=
  match l.find? (¬ passes ·) with | some j => .error (.party j) | none => .ok ()
/-- The values of f on the list l and zero elsewhere, if f gives a value at each member of l. -/
def every (l : List ℕ) (f : ℕ → Option Pair) : Option (ℕ → Pair) :=
  if ∀ m ∈ l, (f m).isSome then some fun m => if m ∈ l then (f m).getD 0 else 0 else none

/-! ## Hashes and outside calls -/
/-- cSHAKE256 from a label and an input to a stream, the first 256 bytes of H, ExpandA out of the transform with the flag that its
bytes sufficed, SHAKE256 for families of sets, ML-DSA-87 on the key of a seed, ML-KEM-1024, and the weights that section 10
computes in floating point: for a row's name and a party, the weight of the estimate at place n in the mean of the piece at
place m. -/
structure Fns where
  (h : String → Bytes → Stream) (fips : Bytes → Out) (mat : Bytes → Mat) (whole : Bytes → Bool) (shake : Bytes → Stream)
  (identity : Bytes → Bytes) (sign : (seed ctx msg rnd : Bytes) → Option Bytes) (verify : (key ctx msg sig : Bytes) → Bool)
  (ek : Bytes → Bytes) (valid : Bytes → Bool) (enc : (ek coins : Bytes) → Bytes × Bytes) (dec : (dz ct : Bytes) → Bytes)
  (weights : (title : Bytes) → (i m n : ℕ) → ℤ)
/-- The stream of H(label, parts), and its first size bytes. -/
def Fns.flow (φ : Fns) (label : String) (parts : List Bytes) : Stream := φ.h label parts.flatten
def Fns.H (φ : Fns) (label : String) (parts : List Bytes) (size := 64) : Bytes := first (φ.flow label parts) size
/-- Sample(V1, V2) on the first 320 blocks of a stream, with each variance as a fraction. -/
def sample (v : (ℕ × ℕ) × (ℕ × ℕ)) (x : Stream) : Option Pair := Rime.gaussianSample v.1 v.2 fun m => x.cut (136 * m.val) 136

/-! ## Encodings -/
/-- The integer in the n bytes from place a on. -/
def num (b : Bytes) (a n : ℕ) : ℕ := number (part b a n)
/-- pack: the values f 0 to f (256 n - 1), at w bits each. -/
def packed (w n : ℕ) (f : ℕ → ℕ) : Bytes := bitPack w fun p : Fin (n * 256) => f p.val
/-- Entry p of a vector mod q, from 0 on and below q. -/
def entry {n : ℕ} (v : Vec n Fq) (p : ℕ) : ℕ := if h : p < n * 256 then (v ⟨p, h⟩).val else 0
/-- The vector mod q of the values at w bits that bytes hold from place a on. -/
def unpackQ (n : ℕ) (b : Bytes) (a w : ℕ) : Vec n Fq := fun p => (unpackAt b a w p.val : ℕ)
/-- The vector of the values of ten bytes each that bytes hold from place a on, mod q. -/
def tens (n : ℕ) (b : Bytes) (a : ℕ) : Vec n Fq := fun p => (num b (a + 10 * p.val) 10 : ℕ)
/-- A function on each coefficient of both parts, and the vector with coefficient f p at place p, counted through both parts. -/
def onEach (f : ℤ → ℤ) (x : Pair) : Pair := (fun p => f (x.1 p), fun p => f (x.2 p))
def pairOf (f : ℕ → ℤ) : Pair := (fun p => f p.val, fun p => f (1280 + p.val))
/-- One bit for each attempt, eight to a byte, low bit first. -/
def bitBytes (K : ℕ) (f : ℕ → Bool) : Bytes := AllLive.Tie.bitsBytes fun k : Fin K => f k.val

/-! ## Rows (sections 3 and 10) -/
/-- A table that matches moments, with B = b / d and m cells in a unit, or Rime's own test and key check. -/
inductive Test | matched (b d m : ℕ) (tab : List ℕ) | own (lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ)
/-- The ramp's weights of estimates, or the number of groups in a family (0 for every group of the size). -/
inductive Estimates | weighed (β₀ β₁ β₂ : ℕ) | family (count : ℕ)
/-- The family is the number of holder sets (0 for all), s the size of a group, and each variance a fraction. A row
with the mark bound names a key that takes bound sessions (Refine.RimeWiderBound). -/
structure Row where
  (T N f family grid : ℕ) (piece noise : (ℕ × ℕ) × (ℕ × ℕ)) (s : ℕ) (estimates : Estimates) (test : Test) (V bits hid K : ℕ)
  (bound : Bool)
/-- Tables 1 to 3. -/
def ramp (T N f family s p₁ p₂ n₁ n₂ β₀ β₁ β₂ V b d bits hid K m : ℕ) (tab : List ℕ) : Row :=
  ⟨T, N, f, family, 10, ((p₁, 1), (p₂, 1)), ((n₁, 1), (n₂, 1)), s, .weighed β₀ β₁ β₂, .matched b d m tab, V, bits, hid, K, false⟩
/-- The rows of section 10, with K, V, hid and the numbers of Rime's test that src/params.rs lists for them. -/
def grouped (T N s count p₁ p₂ n₁ n₂ K V hid lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ) : Row :=
  ⟨T, N, T - 1, 0, 0, ((p₁, 256), (p₂, 256)), ((n₁, 256), (n₂, 256)), s, .family count, .own lnMZ nom tilt off nb, V, 10, hid, K,
    false⟩
def nine : List Row :=
  [ramp 7 10 3 0 3 8738330 347056 28620558 1136706 231694 112516 77813 66500000 207 5000 10 22465 6 20 Table.four,
   ramp 9 13 4 0 3 3324659 132044 70630292 2805182 102376 48276 33214 55500000 83 2000 10 23449 9 10 Table.nine,
   ramp 13 19 6 0 3 359523 14279 243070389 9653884 33003 14348 9865 41600000 419 10000 11 23643 20 10 Table.thirteen,
   ramp 17 25 8 0 3 29849 1186 580856828 23069550 14840 5904 4184 33200000 427 10000 11 24253 50 10 Table.seventeen,
   ramp 17 25 8 30000 2 968439 38463 627030159 24903389 36602 13118 0 34500000 49 1000 11 24704 103 10 Table.drawn,
   grouped 3 10 5 0 153945 6461 813290 34133 11 159400000 22248 195300000000 568700000 32 (-37083821376) 9,
   grouped 3 25 12 1725 61047 2563 8512635 357259 16 163100000 22496 241400000000 827400000 32 (-37754910016) 10,
   grouped 3 64 32 3906 50165 2106 19109439 801987 19 165000000 22622 269500000000 964000000 28 (-34337189790) 10,
   grouped 5 25 9 29516 61047 2563 76444140 3208214 210 109600000 23999 21830000000000 90270000000 26 (-30607010694) 13]
def Row.mark (ρ : Row) : Row := { ρ with bound := true }
def Row.plain (ρ : Row) : Row := { ρ with bound := false }
/-- The nine rows, without the mark and with it. -/
def rows : List Row := nine ++ nine.map Row.mark

/-! ## Sets of parties -/
abbrev Parties := Finset ℕ
/-- The members in rising order. -/
def members (S : Parties) : List ℕ := S.sort
/-- The integer with bit i - 1 set for party i, and the set that an integer of 64 bits names. -/
def bitset (S : Parties) : ℕ := ∑ i ∈ S, 2 ^ (i - 1)
def setOf (n : ℕ) : Parties := (Icc 1 64).filter fun i => n.testBit (i - 1)
/-- The sublists of k entries, in lexicographic order. -/
def sublists : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (sublists k l).map (a :: ·) ++ sublists (k + 1) l
/-- All sets of k parties among 1 to N, in lexicographic order of their rising lists. -/
def allSets (N k : ℕ) : List Parties := (sublists k (List.range' 1 N)).map List.toFinset
/-- The parties that the bytes of x from place a on and below b name: b mod N + 1, for bytes below 256 - 256 mod N. -/
def named (x : Stream) (N a b : ℕ) : Parties := ((Ico a b).filter fun p => (x p).val < 256 - 256 % N).image fun p => (x p).val % N + 1
/-- The place at which set j of a family begins: each set ends where it first has g parties. -/
def begins (x : Stream) (N g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sInf {b | g ≤ #(named x N (begins x N g j) b)}
/-- A family of m sets of g parties from the stream x. If the stream never fills a set, that set is empty. -/
def drawSets (x : Stream) (N g m : ℕ) : List Parties := (List.range m).map fun j => named x N (begins x N g j) (begins x N g (j + 1))
/-- The places of the sets of a list that contain G. -/
def holding (l : List Parties) (G : Parties) : List ℕ := (List.range l.length).filter (G ⊆ l[·]!)

namespace Row
variable (ρ : Row) (φ : Fns)
def form : ℕ := match ρ.estimates with | .weighed .. => 1 | .family _ => 2
/-- The five bytes that name the row. The mark adds 128 to the first one. -/
def tag : ℕ := ρ.form + if ρ.bound then 128 else 0
def title : Bytes :=
  [ρ.tag, ρ.T, ρ.N, if ρ.family = 0 then 0 else 1, match ρ.test with | .matched .. => 1 | .own .. => 0].flatMap (le 1)
/-- The row with no mark that five bytes name. -/
def named (b : Bytes) : Option Row := nine.find? (·.title = b)
def g : ℕ := ρ.N - ρ.T + 1
def L : ℕ := (List.range' 1 (min ρ.g ρ.T)).foldl Nat.lcm 1
def D : ℕ := 2 ^ ρ.grid * ρ.L
def parties : List ℕ := List.range' 1 ρ.N
/-- The numbers that the digest of a row reads (section 4). A negative number is written mod 2^64. -/
def numbers : List ℤ :=
  let four (v : (ℕ × ℕ) × (ℕ × ℕ)) : List ℤ := [v.1.1, v.1.2, v.2.1, v.2.2]
  [(ρ.f : ℤ), ρ.family, ρ.grid, ρ.V, ρ.bits, ρ.hid, ρ.K] ++ four ρ.piece ++ four ρ.noise ++
  (match ρ.estimates with
    | .weighed β₀ β₁ β₂ => [(1 : ℤ), ρ.s, β₀, β₁, β₂]
    | .family count => [(2 : ℤ), 24, ρ.s, count] ++ four ρ.noise) ++
  match ρ.test with
    | .matched b d m tab => [(1 : ℤ), b, d, m] ++ tab.map Int.ofNat
    | .own lnMZ nom tilt off nb => [(2 : ℤ), lnMZ, nom, tilt, off, nb]
def digest : Bytes := φ.H "row" [ρ.title, ρ.numbers.flatMap fun x => le 8 (x % 2 ^ 64).toNat]
/-- Holders(row). -/
def holders : List Parties :=
  if ρ.family = 0 then allSets ρ.N ρ.g else
  drawSets (φ.shake (Rime.ascii "rime-wider/family" ++ le 1 ρ.T ++ le 1 ρ.N ++ le 4 ρ.family)) ρ.N ρ.g ρ.family
/-- The list of groups. -/
def groups : List Parties :=
  match ρ.estimates with
  | .family (count + 1) => drawSets
      (φ.shake (Rime.ascii "rime-wider/groups" ++ le 1 ρ.T ++ le 1 ρ.N ++ le 1 ρ.s ++ le 4 (count + 1))) ρ.N ρ.s (count + 1)
  | _ => allSets ρ.N ρ.s
/-- The places of the pieces that party i holds, and of its groups. -/
def held (i : ℕ) : List ℕ := holding (ρ.holders φ) {i}
def own (i : ℕ) : List ℕ := holding (ρ.groups φ) {i}
/-- A signer set: T parties among 1 to N. -/
def Quorum (S : Parties) : Prop := #S = ρ.T ∧ S ⊆ Icc 1 ρ.N
end Row
/-- The sets of a row have their sizes. Five rows draw no family, and there this always holds (Plain in Sums). At the other four it
says that the stream fills each set, and nothing on which sets these are, so it carries no privacy. At SHAKE256 that
is a fact on four fixed inputs, which Laws.fills proves. -/
def Fills (φ : Fns) (ρ : Row) : Prop := (∀ U ∈ ρ.holders φ, #U = ρ.g) ∧ ∀ G ∈ ρ.groups φ, #G = ρ.s
/-- The same for the row that a record or a description names. -/
def Served (φ : Fns) (b : Bytes) : Prop := ∀ ρ ∈ Row.named (b.take 5), Fills φ ρ
end Refine.RimeWider
