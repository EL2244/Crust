-- Counterpart under static corruption: `MoulinHelped.Model.Program`.
import Moulin.Model.Functions
import MoulinMajority.Model.Field
import MoulinHelped.Adaptive.Model.Bad
/-! # The arithmetic programs of preprocessing and key generation

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

A program is a tree of rounds that acts on secret-shared values mod P of any kind S. In each round it opens a list of
quadratic relations. A product opens less a fresh random mask, so the mask plus the opened value is a fresh sharing of
the product. Only the values that are meant to be public open with no mask. The random signs that a program reads come
from opened squares, which the engine makes before the program starts.

batchProgram prepares signing attempts before any message is known, and keygenProgram makes the key. A vector is a
function on places, and its length stands where a step reads it. -/
open Moulin Moulin.Proof.Nonce
noncomputable section
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

/-- A relation: the sum of the products in pairs, plus v. If mask is set, the relation opens less the next unused random
value of the plain deal (false) or of the kept deal (true). -/
structure Relation (S : Type) where (pairs : List (S × S)) (v : S) (mask : Option Bool)
/-- A program. In each round it opens relations, and for each of them it gets the opened value and the sharing of mask
plus that value. -/
inductive Program (S β : Type) | done (b : β) | fail | step (c : List (Relation S)) (k : List (Fp × S) → Program S β)
/-- Runs one program after another. -/
def Program.bind : Program S α → (α → Program S β) → Program S β
  | done a, f => f a
  | fail, _ => fail
  | step c k, f => step c fun r => (k r).bind f
instance : Monad (Program S) := { pure := .done, bind := Program.bind }
/-- Two programs side by side. Each round holds the relations of the first and then those of the second. -/
def Program.par : Program S α → Program S β → Program S (α × β)
  | done a, p => (a, ·) <$> p
  | step c k, step c' k' => step (c ++ c') fun r => (k (r.take c.length)).par (k' (r.drop c.length))
  | step c k, done b => (·, b) <$> step c k
  | _, _ => fail
/-- n programs side by side. -/
def all (n : ℕ) (p : ℕ → Program S α) [Zero α] : Program S (ℕ → α) := (fun l i => l.getD i 0) <$>
  ((List.range n).map p).foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])
/-- The program aborts unless p holds. -/
def need (p : Prop) : Program S Unit := if p then pure () else .fail
variable [AddCommGroup S] [Module Fp S] [One S]
/-- A list of pairs of vectors, to be multiplied. -/
abbrev Pairs (S : Type) := List ((ℕ → S) × (ℕ → S))
/-- One round that opens n relations. -/
def openRelations (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) : Program S (ℕ → Fp × S) :=
  .step ((List.range n).map fun i => ⟨p.map fun x => (x.1 i, x.2 i), v i, mask⟩) fun r => pure (r.getD · 0)
/-- One round that reveals n relations with no mask. -/
def reveal (n : ℕ) (p : Pairs S) (v : ℕ → S) : Program S (ℕ → Fp) := (fun r i => (r i).1) <$> openRelations none n p v
/-- One round that opens n relations under masks, and gives fresh sharings of their values. -/
def maskedOpen (kept : Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) : Program S (ℕ → S) := (fun r i => (r i).2) <$> openRelations kept n p v
/-- n multiplications of shared values. -/
def mulShared (n : ℕ) (x y : ℕ → S) : Program S (ℕ → S) := maskedOpen false n [(x, y)] 0
/-- The bit (1 + e) / 2 of a sign e. -/
def bit (e : S) : S := (2 : Fp)⁻¹ • (1 + e)
/-- The vector from place n on. -/
def after (n : ℕ) (x : ℕ → α) : ℕ → α := fun i => x (n + i)

/-- Any function f of a two-bit digit, as a linear function of its two bits and their product. -/
def onDigit (f : ℕ → Fp) (low high pair : S) : S :=
  f 0 • 1 + (f 1 - f 0) • low + (f 2 - f 0) • high + (f 0 - f 1 - f 2 + f 3) • pair
/-- A number of 2 g shared bits, with the product of each pair of bits. -/
structure Num (S : Type) where (g : ℕ) (bits pairs : ℕ → S)
/-- The value of the bits. -/
def Num.val (x : Num S) : S := ∑ j ∈ range (2 * x.g), (2 : Fp) ^ j • x.bits j
/-- For each two-bit digit of x, most significant first, the shared bits [digit < digit of k] and [digit = digit of k]. -/
def Num.segments (x : Num S) (k : ℕ) : List (S × S) := (List.range x.g).reverse.map fun i =>
  let on (f : ℕ → Prop) := onDigit (fun d => if f d then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i)
  (on (· < k / 4 ^ i % 4), on (· = k / 4 ^ i % 4))
/-- One round of a comparison tree, which merges neighbouring segments. -/
def mergeRound : List (S × S) → Program S (List (S × S))
  | x :: y :: l => (fun z => (x.1 + z.1 0, z.1 1) :: z.2) <$>
      (mulShared (if l = [] then 1 else 2) (fun _ => x.2) fun i => if i = 0 then y.1 else y.2).par (mergeRound l)
  | l => pure l
/-- The first n rounds of a comparison tree. -/
def mergeRounds : ℕ → List (S × S) → Program S (List (S × S)) | 0, l => pure l | n + 1, l => mergeRound l >>= mergeRounds n
/-- The shared bit [x < k] for a public k, in five rounds. -/
def Num.less (x : Num S) (k : ℕ) : Program S S := (fun l => (l.headD 0).1) <$> mergeRounds 5 (x.segments k)
/-- Reveals n shared values, and aborts unless each is a bit. -/
def revealBits (n : ℕ) (lt : ℕ → S) : Program S (ℕ → Fp) := do
  let y ← reveal n [] lt; need (∀ i < n, y i = 0 ∨ y i = 1); pure y
/-- The products of g pairs of bits. -/
def paired (g : ℕ) (b : ℕ → S) : Program S (ℕ → S) := mulShared g (fun i => b (2 * i + 1)) fun i => b (2 * i)
/-- One round that multiplies monomials of disjoint sets of bits. -/
def monomials (stage : List (ℕ × ℕ)) (m : ℕ → S) : Program S (ℕ → S) := do
  let part (a : ℕ) := (List.range 128).filter fun x => 0 < x ∧ x &&& a = x
  let sets := stage.flatMap fun s => (part s.1).product (part s.2)
  let p ← mulShared sets.length (fun i => m (sets.getD i 0).1) fun i => m (sets.getD i 0).2
  pure fun x => (sets.findIdx? fun s => s.1 ||| s.2 = x).elim (m x) p
/-- The one-hot vector of the top seven bits of a 44-bit number, whose places 0 to 119 name the cells of the mask. -/
def Num.oneHot (x : Num S) : Program S (ℕ → S) := do
  let m (s : ℕ) : S := if s = 0 then 1 else if s = 6 then x.pairs 19 else if s = 24 then x.pairs 20
    else if s = 96 then x.pairs 21 else x.bits (37 + s.log2)
  let m ← monomials [(96, 24), (6, 1)] m >>= monomials [(120, 7)]
  pure fun j => ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 • m s
/-- The noise and the mask of the rejection test, for K attempts, where attempt i has the bits b i. The noise E is built
from comparisons of random numbers with public thresholds and from uniform low bits. Each attempt has two candidates
for the mask r, and the bits [r < P] are revealed. An attempt keeps the first candidate below P, and gives E + r
followed by the one-hot cell bits of r. It is void if neither candidate passes. -/
def noiseAndMasks (K : ℕ) (b : ℕ → ℕ → S) : Program S (ℕ → Option (ℕ → S)) := do
  let p ← all K fun i => paired 320 fun j => b i (if j < 552 then j else j + 124)
  let gate (k : ℕ) : Num S := ⟨22, after (676 + 44 * (k % 2)) (b (k / 2)), after (276 + 22 * (k % 2)) (p (k / 2))⟩
  let test (n : ℕ) := let i := n / 15; let u := n % 15
    if u < 13 then Num.less ⟨23, after (46 * min u 11) (b i), after (23 * min u 11) (p i)⟩ (th (.ofNat 13 u))
    else (gate (2 * i + u - 13)).less P
  let (lt, hot) ← (all (15 * K) test).par (all (2 * K) fun k => (gate k).oneHot)
  let gn (i : ℕ) : S := ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) • lt (15 * i + u) +
    ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) • b i (552 + j)
  let (y, tied) ← (revealBits (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2)).par
    (all (2 * K) fun k => maskedOpen true 121 [] fun | 0 => gn (k / 2) + (gate k).val | j + 1 => hot k j)
  pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (y · = 1)).map tied else none

/-- The names of the vectors that a party keeps after the commit point. Each has a half mod P and a half mod q. -/
inductive Output
  /-- The key s and its scaled autocorrelation mod P, beside s1 mod q. In key generation the half mod q is 0, and in a resharing an old party holds its whole
  stored share here, tags included. -/
  | key
  /-- The mask under which the key opens once a batch is committed. In a resharing, all kept values at the commit point,
  and later the masks of the stored share. -/
  | keyMask
  /-- The masks that tie the sharing of s1 mod P to its sharing mod q. -/
  | tieMask
  /-- The random values from which the seed ρ of the matrix comes. -/
  | seedCoin
  /-- The 20-bit numbers whose multiples by q mask the public vector when it opens mod P. -/
  | quotient
  /-- The two result bits of the key test. -/
  | testBits
  /-- The nonce of attempt i mod P, beside its rounding mask mod q. -/
  | nonce (i : ℕ)
  /-- The sum over the 11 polynomials of the scaled products of the nonce of attempt i with the conjugate of the key mask, held by slots of the transform. -/
  | cross (i : ℕ)
  /-- E + r of attempt i, followed by the one-hot cell bits of r. -/
  | noise (i : ℕ)
  /-- In a batch the MAC keys and masks of the fast online phase. In key generation the blinding value, the tag key and
  the masks of the share tags. -/
  | macKeys
  /-- The random values of the tag test. -/
  | tagTest
  /-- In a resharing, an old party's own part of the kept values. In a ready batch, the party's share of the deposit. -/
  | part
  /-- A pad that cancels in the sum over the holders, or over the new parties of a resharing. After the commit point an old party of a resharing holds this pad
  less its own part of the kept values. -/
  | pad
  /-- A party's wide integer masks in key generation. -/
  | wideMask
/-- The result of a program: revealed gives the public part of the nonce of each attempt that is not void, and shared
gives the outputs mod P. -/
structure Outputs (S : Type) where (revealed : ℕ → Option (ℕ → Fp)) (shared : Output → ℕ → S)
/-- Slot k of the number-theoretic transform mod P of polynomial b of x. -/
def slot (x : ℕ → S) (b k : ℕ) : S := ntt (fun i => x (256 * b + i)) (.ofNat 256 k)
/-- The public scale of polynomial b: one value for the five polynomials that face s1, another for the six that face s2. -/
def scaleOf (r : Row) (b : ℕ) : Fp := if b < 5 then r.sc1 else r.sc2
/-- The first n values of x, and 0 after them. -/
def below (n : ℕ) (x : ℕ → S) : ℕ → S := fun i => if i < n then x i else 0
variable (r : Row) (kept e : ℕ → S)

/-- The nonces of four attempts, 11,264 coordinates from 22 signs each. A Hadamard matrix mixes the coordinates, and the
last sign multiplies each. The result opens less the uniform masks cx. -/
def nonceBlock (cx : ℕ → S) : Program S (ℕ → Fp) := do
  let half (w : Fin 14 → ℤ) (g : ℕ) : S := (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (11264 * i + g)
  let made ← mulShared 11264 (half V) fun g => ∑ i ∈ Ico 14 21, bit (e (11264 * i + g))
  reveal 11264 [(after (11264 * 21) e, fun g => ∑ h, (Hd (.ofNat _ g) h : Fp) • (half M h + made h))] (-cx)
/-- The program of a batch of K attempts, where attempt i uses rounding candidate live i. -/
def batchProgram (K : ℕ) (live : ℕ → ℕ) : Program S (Outputs S) := do
  let cx (i : ℕ) := after (2816 * live i) kept; let m := after (5632 * K) kept
  let attempts : Program S _ := do
    let y ← all (K / 4) fun b => nonceBlock (after (247808 * b) e) fun g => cx (4 * b + g / 2816) (g % 2816)
    let shown (i : ℕ) := below 2816 (after (2816 * (i % 4)) (y (i / 4)))
    let nx (i : ℕ) := below 2816 fun g => cx i g + shown i g • (1 : S)
    let u ← all K fun i => maskedOpen true 256
      ((List.range 11).map fun b => (fun k => scaleOf r b • slot (nx i) b k, fun k => slot m b (255 - k))) 0
    pure (shown, nx, u)
  let ((shown, nx, u), coin) ← attempts.par (noiseAndMasks K fun i j => bit (e (61952 * K + 764 * i + j)))
  pure ⟨fun i => (coin i).map fun _ => shown i, fun
    | .keyMask => below 2816 m | .nonce i => (coin i).elim 0 fun _ => nx i | .cross i => (coin i).elim 0 fun _ => u i
    | .noise i => (coin i).getD 0 | .macKeys => below (4 + 1284 * K) (after (6130 * K + 2816) kept) | _ => 0⟩

/-- The autocorrelation of the scaled key, and the sum of squares of its side coefficients, each divided first by the square of the first scale. -/
def gram (s : ℕ → S) : Program S ((ℕ → S) × S) := do
  let half ← maskedOpen true 128 ((List.range 11).map fun b => (fun k => scaleOf r b ^ 2 • slot s b k, fun k => slot s b (255 - k))) 0
  let gm := below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)
  let low (i _ : ℕ) : S := ((r.sc1 : Fp) ^ 2)⁻¹ • gm i
  pure (gm, (← maskedOpen false 1 ((List.range 127).map fun i => (low (i + 1), low (i + 1))) 0) 0)
/-- The two bits of the key test for the values x, by comparisons under the uniform masks c. -/
def keyTest (c : ℕ → Num S) (x : ℕ → S) : Program S (ℕ → S) := do
  let o ← reveal 2 [] fun i => x i + (c i).val
  let cap (i : ℕ) : ℕ := if i = 0 then r.cap0 else r.cap1
  let l ← all 4 fun n => (fun l j => l.getD j 0) <$> mergeRounds 4 ((c (n / 2)).segments
    (if n % 2 = 0 then (o (n / 2)).val + 1 else (o (n / 2) - cap (n / 2)).val))
  maskedOpen true 2 [(fun i => (l (2 * i) 0).2, fun i => (l (2 * i) 1).1), (fun i => -(l (2 * i + 1) 0).2, fun i => (l (2 * i + 1) 1).1)]
    fun i => (l (2 * i) 0).1 - (l (2 * i + 1) 0).1 + if (o i).val < cap i then 1 else 0
/-- A primitive cube root of 1 modulo P. -/
def omega : Fp := 15615747618011
/-- The cube root of a cube that all parties take. -/
def cubeRoot (y : Fp) : Fp := y ^ 3661460056747
/-- A uniform value in {-1, 0, 1} for each of n shared values a. The masked square and the cube of a are opened, and the
run stops if a cube is 0. Then u = a / root(a^3) is a uniform cube root of 1, and (u - u^2) / (omega - omega^2) is 0,
1 or -1. -/
def trits (n : ℕ) (a : ℕ → S) : Program S (ℕ → S) := do
  let sq ← mulShared n a a
  let y ← reveal n [(a, sq)] 0
  need (∀ i < n, y i ≠ 0)
  pure <| below n fun i => (omega - omega ^ 2)⁻¹ • ((cubeRoot (y i))⁻¹ • a i - (cubeRoot (y i))⁻¹ ^ 2 • sq i)
/-- The program of key generation. Coefficient i of the key is 3 t_(2 i) + t_(2 i + 1) for uniform trits t, so it is
uniform on [-4, 4], as in FIPS 204. The program also makes the autocorrelation, the quotient mask of 20-bit numbers and the two
bits of the key test. -/
def keygenProgram : Program S (Outputs S) := do
  let b (i : ℕ) := bit (e i)
  let keyed : Program S _ := do
    let t ← trits 5632 (after 33 kept)
    let s (i : ℕ) : S := (3 : Fp) • t (2 * i) + t (2 * i + 1)
    (maskedOpen true 4352 [] fun i => if i < 2816 then s i else ∑ j ∈ range 20, (2 : Fp) ^ j • b (20 * (i - 2816) + j)).par (gram r s)
  let gates : Program S (ℕ → (ℕ → S) × Fp) := all 6 fun c => do
    let p ← paired 22 (after (30720 + 44 * c) b)
    let lt ← Num.less ⟨22, after (30720 + 44 * c) b, p⟩ P
    pure (p, (← revealBits 1 fun _ => lt) 0)
  let ((tied, gm, x1), gates) ← keyed.par gates
  let found := (List.range 6).filter fun c => (gates c).2 = 1
  need (2 ≤ found.length)
  let bits ← keyTest r (fun i => let c := found.getD i 0; ⟨22, after (30720 + 44 * c) b, (gates c).1⟩)
    fun i => if i = 0 then ((r.sc1 : Fp) ^ 2)⁻¹ • gm 0 else x1
  pure ⟨fun _ => none, fun
    | .key => fun i => if i < 2816 then tied i else gm (i - 2816) | .quotient => after 2816 tied | .testBits => bits
    | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | .macKeys => below 2968 (after 10147 kept)
    | .tagTest => below 56 (after 13115 kept) | _ => 0⟩
end MoulinHelped.Adaptive
