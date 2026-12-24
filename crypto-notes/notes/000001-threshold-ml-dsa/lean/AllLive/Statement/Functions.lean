import Rime.Model.Functions
/-! # The all-live signer: rows, and the functions that call no hash

Sections 3 to 6 of specs/all-live.md. Integers are unbounded, and division rounds down at a positive divisor. A stacked
vector is a `Pair` of 1,280 and 1,536 integers. Party `i : Fin N` has the number `i + 1`. The sampler, the first part of
Steer and Combine are Rime's functions. -/
noncomputable section
namespace AllLive
open Classical Common Finset
open Rime (B Key Strings Challenge Cells times conj cells least le gaussianSample)

/-- The two kinds of pieces. -/
inductive Kind | narrow | stock deriving DecidableEq
/-- A row of parameters: the kind of pieces, `T` of `N`, the variance `V`, `bnd = 10^4 B`, the bits of a cell, the deviation
that steering reads, the attempts `K` of a session, the cells `m` in a unit, the weights and density of narrow pieces, and the
table of the local test. -/
structure Row where (kind : Kind) (T N V bnd bits hid K m : ℕ) (weights : List ℕ) (dense : ℕ) (tab : List ℕ)
/-- The part of the variance that the test of a piece holds in reserve. -/
def V₀ : ℕ := 2 * 1183 ^ 2
/-- The filter on challenges: the squares of coefficients 1 to 127 of `c c*` sum to at most 1,250. -/
def Filter (c : Challenge) : Prop := ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, times c (conj c) d ^ 2 ≤ 1250
/-- `wt(a, b)`: the inner product of the first parts plus 32 times that of the second parts. -/
def wt (a b : Pair) : ℤ := ∑ j, a.1 j * b.1 j + 32 * ∑ j, a.2 j * b.2 j
/-- The shift `c x`, over the integers. -/
def shift (c : Challenge) (x : Pair) : Pair := (scale c x.1, scale c x.2)
/-- Coefficient `j`, counted through both parts from 0. -/
def coef (x : Pair) (j : ℕ) : ℤ :=
  if h : j < 5 * 256 then x.1 ⟨j, h⟩ else if h' : j - 1280 < 6 * 256 then x.2 ⟨j - 1280, h'⟩ else 0
/-- `pack(x + 7, 4)`: two coefficients in a byte, the first in the low half. -/
def pack (x : Pair) : B 1408 := fun p =>
  .ofNat _ (((coef x (2 * p) + 7) % 16).toNat + 16 * ((coef x (2 * p + 1) + 7) % 16).toNat)
/-- The piece that 1,408 bytes hold. -/
def unpack (b : B 1408) : Pair :=
  let f (j : ℕ) : ℤ := ((b (.ofNat _ (j / 2))).val / 16 ^ (j % 2) % 16 : ℕ) - 7
  (fun j => f j, fun j => f (1280 + j))
/-- A key of ML-DSA-65 from its digits: each coefficient is a digit from 0 to 8, less 4. -/
def keyOf (b : Vec 5 (Fin 9) × Vec 6 (Fin 9)) : Pair := (fun j => (b.1 j : ℤ) - 4, fun j => (b.2 j : ℤ) - 4)
/-- A mask: ten bytes for each of 1,280 values, modulo `q`. -/
def maskOf (X : Vec 5 (B 10)) : Vec 5 Fq := fun p => (le (X p) : ℕ)
/-- The message that ML-DSA signs: a zero byte, the length of the context, the context and the message. -/
def format (ctx msg : Bytes) : Bytes := 0 :: .ofNat 256 ctx.length :: ctx ++ msg

namespace Row
variable (r : Row)
abbrev Party := Fin r.N
/-- One vector of cells for each attempt. -/
abbrev Wraps := Fin r.K → Pad r.bits
/-- Any `h` pieces hide the key. -/
def h : ℕ := r.N - r.T + 1

/-! ## Pieces (section 4) -/
/-- A narrow piece from one byte a coefficient. In the first part bit `e` gives the sign of weight `e`, and the value is half
the sum. In the second part the value is the sign that bit 7 gives if bits 0 to 6 are below `dense`, and else 0. -/
def narrow (b : Vec 5 (Fin 256) × Vec 6 (Fin 256)) : Pair :=
  (fun j => (∑ e : Fin r.weights.length, if (b.1 j).val.testBit e then (r.weights[e] : ℤ) else -r.weights[e]) / 2,
   fun j => if (b.2 j).val % 128 < r.dense then 1 - 2 * ((b.2 j).val / 128 : ℕ) else 0)
/-- Party `i` draws coefficient `j` of a stock piece. -/
def Draws (i : r.Party) (j : ℕ) : Prop := (i.val + 1 + j) % r.N < r.T
/-- A stock piece: an ordinary secret with zeros outside the party's coefficients. -/
def window (i : r.Party) (s : Pair) : Pair :=
  (fun j => if r.Draws i j then s.1 j else 0, fun j => if r.Draws i (1280 + j) then s.2 j else 0)
/-- The test of a piece. -/
def Passes (x : Pair) : Prop :=
  let a (d : Fin 256) : ℤ := ∑ l, times (part x.1 l) (conj (part x.1 l)) d + 32 * ∑ l, times (part x.2 l) (conj (part x.2 l)) d
  let room : ℤ := 32 * r.bnd ^ 2 * (r.V - V₀) - 49 * 10 ^ 8 * a 0
  0 ≤ room ∧ 4 * 1250 * 10 ^ 16 * ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, a d ^ 2 ≤ room ^ 2 ∧
    match r.kind with
    | .narrow => size x.1 ≤ r.weights.sum / 2 ∧ size x.2 ≤ 1
    | .stock => size x.1 ≤ 4 ∧ size x.2 ≤ 4

/-! ## The local test (section 5) -/
/-- The number of edges that the score reaches, for the nonce `y`, the shift `v` and the pad. -/
def reached (y v : Pair) (pad : ℤ) : ℕ :=
  let Z : ℤ := 32 * r.V
  let left := pad * |pad| * r.m ^ 2 * Z * (r.bnd ^ 2 * Z - 10 ^ 8 * wt v v)
  let gap (j : ℕ) : ℤ := ((j : ℤ) - 10 * r.m) * r.bnd * Z - 10 ^ 4 * r.m * wt y v
  card {j ∈ range (20 * r.m + 1) | (2 ^ 31 + 2 ^ 59 + 2 ^ 87) * (gap j * |gap j|) ≤ left}
/-- Accept, for the piece `x`, three values `g` of variance `2^31` and a coin of 64 bits. -/
def accept (x y : Pair) (c : Challenge) (g : Fin 3 → ℤ) (coin : B 8) : Bool :=
  decide (le coin / 2 < r.tab.getD (r.reached y (shift c x) (g 0 + 2 ^ 14 * g 1 + 2 ^ 28 * g 2)) 0)
/-- The number of calls of Sample that give three values for each attempt. -/
def padDraws : ℕ := (3 * r.K + 1279) / 1280
/-- The three values of attempt `k`, from the first parts of these calls, one after the other. -/
def padValues (G : Fin r.padDraws → Pair) (k : Fin r.K) (e : Fin 3) : ℤ :=
  (G ⟨(3 * k + e) / 1280, by have := k.2; have := e.2; unfold padDraws; omega⟩).1 ⟨(3 * k + e) % 1280, by omega⟩

/-! ## From commitments to a challenge (section 6) -/
/-- Cell: the high `bits` bits of `w + (w >> 10)`. -/
def cell (w : Vec 6 Fq) : Pad r.bits := fun p => ((((w p).val + (w p).val / 2 ^ 10) / 2 ^ (23 - r.bits) : ℕ) : ZMod _)
/-- Open, on the sum of the cells once the pads are taken off. -/
def opened (x : Pad r.bits) : Vec 6 Fq := fun p => (((2 * (x p).val + r.N) * q / 2 ^ (r.bits + 1) : ℕ) : Fq)
/-- The second part of Steer: among the eight candidates whose challenge passes the filter, the first of least score. -/
def choose (t : Vec 6 Fq) (C : Cells) (c : Fin 8 → Challenge) : Option (Fin 8) :=
  let t0 : Vec 6 ℤ := fun p => (low t p * 2 ^ 19 + q / 2) / q
  let r2 : ℤ := (r.hid * 24 / 10 * 2 ^ 19 / q : ℕ)
  least ((List.finRange 8).filter fun m => Filter (c m)) fun m => ∑ p,
    let x := (C.o m p + scale (c m) t0 p + 32768) % 2 ^ 16 - 32768
    let d := 16384 - min |x| 32767
    let g := max (r2 - |d|) 0 / 4
    if 0 ≤ d then g ^ 2 else 2 * (r2 / 4) ^ 2 - g ^ 2
end Row
/-- What a party keeps of a pick: the commitment hash and the challenge. -/
structure Pick where (ctilde : Bytes) (c : Challenge)
/-- Steer, with its sixteen calls of the hash of FIPS 204. -/
def Row.steer (r : Row) {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (t : Vec 6 Fq) (mu : Bytes)
    (w : Vec 6 Fq) : Prog Q R (Option Pick) := do
  let C := cells A r.hid w
  let ct ← each 8 fun j => take 48 <$> hash (mu ++ w1Encode (C.w1 j))
  let c ← each 8 fun j => sampleInBall <$> hash (ct j)
  pure ((r.choose t C c).map fun j => ⟨ct j, c j⟩)
end AllLive
