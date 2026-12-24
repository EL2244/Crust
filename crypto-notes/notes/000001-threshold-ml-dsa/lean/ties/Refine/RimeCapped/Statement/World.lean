import Whiteout.Statement.Game
import Refine.Gauss.Statement
import Refine.Mldsa.Abs
import Rime.Model.Encoding
/-! # Rime under two counts: hashes, encodings and rows

The files World, Samplers, Tests, Counts, Session, Keys and Coordinator write specs/rime-capped.md, without the step, cue and echo of a message, as functions on bytes and
integers, in the order and in the names of that text, with the kind of each refusal. This file holds its sections 2 and 3. A
vector is a function from the place p to the coefficient p mod 256 of polynomial p / 256. Integers are exact: nothing here wraps. -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204
open Rime (ascii)

/-- Why a step refuses. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | refused | spent
def need (p : Prop) (w : Why) : Except Why Unit := if p then .ok () else .error w
/-- The value, or a refusal for the reason w. -/
def must {α : Type} (w : Why) : Option α → Except Why α | some x => .ok x | none => .error w
/-- A failed test names the least party from 1 to T that fails it. -/
def blame (T : ℕ) (passes : ℕ → Prop) : Except Why Unit :=
  match (List.range' 1 T).find? (¬ passes ·) with | some j => .error (.party j) | none => .ok ()
/-- The values of f, if f gives one at each number below n. -/
def every {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → Option α) : Option (ℕ → α) :=
  if ∀ i < n, (f i).isSome then some fun i => (f i).getD default else none

/-! ## Hashes and outside calls -/
/-- SHAKE256, cSHAKE256 under a label, F, ML-DSA-87 on the key of a seed, ML-DSA-65.Verify and ML-KEM-1024, as functions. -/
structure Fns where
  (shake : Bytes → ℕ → Fin 256) (labelled : (label input : Bytes) → ℕ → Fin 256)
  (F : (key : Bytes) → (purpose counter : ℕ) → (label : Bytes) → ℕ → Fin 256)
  (identity : Bytes → Bytes) (sign : (seed ctx msg rnd : Bytes) → Option Bytes) (verify stock : (key ctx msg sig : Bytes) → Bool)
  (ek : Bytes → Bytes) (valid : Bytes → Bool) (enc : (ek coins : Bytes) → Bytes × Bytes) (dec : (dz ct : Bytes) → Bytes)
/-- The first n bytes of a stream. -/
def first (o : ℕ → Fin 256) (n : ℕ) : Bytes := (List.range n).map o
/-- Each part after its length in eight bytes. -/
def framed (parts : List Bytes) : Bytes := parts.flatMap fun x => le 8 x.length ++ x
namespace Fns
variable (φ : Fns)
def headed (head : String) (parts : List Bytes) (size : ℕ) : Bytes :=
  first (φ.shake (ascii head ++ List.replicate (64 - head.length) 0 ++ framed parts)) size
def HK (tag : String) (parts : List Bytes) (size := 64) : Bytes := φ.headed ("rime/keygen/" ++ tag) parts size
def HR (tag : String) (parts : List Bytes) (size := 64) : Bytes := φ.headed ("rime/capped-65/" ++ tag) parts size
def H (tag : String) (parts : List Bytes) (size := 64) : Bytes := first (φ.labelled (ascii ("rime-capped/" ++ tag)) (framed parts)) size
/-- The 136 bytes of F. The purposes are ID = 1, PIECE = 7, TOKEN = 15 and CHECK = 16. -/
def block (key : Bytes) (purpose counter : ℕ) (label : Bytes) : Bytes := first (φ.F key purpose counter label) 136
/-- Bytes. The uses are FIRST = 1, COARSE = 2, FINE = 3 and COIN = 4. -/
def stream (tk : Bytes) (use j r s size : ℕ) : Bytes := φ.H "draw" [tk, le 1 use, le 2 j, le 2 r, le 1 s] size
/-- SampleInBall on at most 256 bytes. -/
def ball (ctilde : Bytes) : Option R := sampleInBall ml65 ⟨φ.shake, φ.shake⟩ Mldsa.used ctilde
end Fns

/-! ## Encodings -/
/-- The integer in the n bytes from place i on. -/
def num (b : Bytes) (i n : ℕ) : ℕ := number (part b i n)
/-- Entry p of a list of numbers, as an integer. -/
def nth (l : List ℕ) (p : ℕ) : ℤ := (l[p]! : ℕ)
/-- A decoder refuses every string but the one encoding of a value in range. -/
def decode {α : Type} (ok : α → Prop) (enc : α → Bytes) (b : Bytes) : Option α :=
  if h : ∃ v, ok v ∧ enc v = b then some h.choose else none
/-- The bytes of a string of K bits, and the bits of such a string. -/
def bitsLen (K : ℕ) : ℕ := (K + 7) / 8
def takeBits (K : ℕ) : Bytes → Option (List Bool) := decode (·.length = K) bitsToBytes
def most (M : ℕ) : ℕ := 256 / M * M
def room (M n : ℕ) : ℕ := 256 * n / most M + 8 * n.sqrt + 64
def digits (b : Bytes) (M n : ℕ) : Option (List ℕ) :=
  let v := (b.filter (·.val < most M)).map (·.val % M); if n ≤ v.length then some (v.take n) else none
def bits (M g : ℕ) : ℕ := (M ^ g - 1).size
def group (M : ℕ) : ℕ := (((List.range' 1 64).filter (M ^ · ≤ 2 ^ 64)).argmin fun g => (bits M g : ℚ) / g).getD 1
def enc (M : ℕ) (v : List ℕ) : Bytes := let g := group M
  bitsToBytes ((List.range ((v.length + g - 1) / g)).flatMap fun a =>
    let x := part v (g * a) g; integerToBits (Nat.ofDigits M x) (bits M x.length))
def encLen (M n : ℕ) : ℕ := (n / group M * bits M (group M) + bits M (n % group M) + 7) / 8
/-- The first n polynomials of a vector, in the form of FIPS 204, and pack(v, m) on entries from 0 on and below 2^m. -/
def polys (n : ℕ) (v : ℕ → ℤ) : Vector R n := .ofFn fun l => .ofFn fun i => v (256 * l + i)
def packed (m n : ℕ) (v : ℕ → ℤ) : Bytes := (polys n v).toList.flatMap (simpleBitPack · (2 ^ m - 1))
/-- The entries of a string of values of m bits. -/
def unpacked (m : ℕ) (b : Bytes) (p : ℕ) : ℤ := bitsToInteger (part (bytesToBits b) (m * p) m)
/-- The entries of a vector mod q, from 0 on and below q. -/
def entries {n : ℕ} (v : Vector Rq n) (p : ℕ) : ℕ := (v[p / 256]!)[p % 256]!.val

/-! ## Rows -/
/-- The integers of a row, in the order of Tables 2, 3 and 4. -/
structure Row where
  (number T b1 bA bB L L' L'' m hA hB cA cB d0 cap S0 K ns : ℕ)
  (X1 X2 nb1 nb2 f1 f2 lm Qa Q B1 B2 : ℕ)
  (chi a1 a2 nr fm fe nc lv dl : ℕ) (counts : List ℕ)
def rows : List Row :=
  [⟨1, 7, 553, 5939, 34207, 24, 4, 56, 34, 7, 11, 11792798205797990400, 7790598196101709824, 6, 139, 31287, 1, 1,
    1613400000, 10108000, 18, 15, 10, 290, 6228, 2412000, 1185000, 14944000000, 573230000000,
    116000, 27, 2539, 4173709, 54736, 28, 10000000, 8684, 157,
    [8670000, 7790000, 6670000, 5380000, 4070000, 2860000, 1870000, 1120000, 619000, 321000, 157000, 71900, 30600, 11900, 4530, 1670, 592, 207, 73, 27, 11, 5, 2, 1, 1, 0]⟩,
   ⟨2, 7, 526, 5939, 30065, 24, 4, 55, 34, 7, 11, 11792798205797990400, 7411781251881762816, 6, 140, 31336, 3, 2,
    31681000, 3343800, 16, 14, 944, 982, 16041, 133600000, 19780000, 248470000000, 8899600000000,
    38400, 1515, 3007, 6796434, 50203, 36, 10000000, 43720, 564,
    [8110000, 6940000, 5610000, 4320000, 3110000, 2080000, 1260000, 706000, 366000, 177000, 81400, 37300, 16300, 6730, 2720, 1080, 402, 155, 59, 23, 9, 4, 2, 1, 1, 0]⟩,
   ⟨3, 9, 644, 8560, 38655, 31, 4, 66, 28, 8, 13, 10968064627597901824, 6605600158443241472, 9, 152, 30467, 2, 2,
    199950000, 6345100, 17, 14, 178, 452, 9389, 5247000, 1228000, 15493000000, 727150000000,
    77100, 836, 3146, 6207361, 64436, 34, 10000000, 19598, 268,
    [9030000, 8250000, 7070000, 5710000, 4330000, 3060000, 2060000, 1250000, 699000, 362000, 181000, 85300, 37900, 16000, 6400, 2460, 906, 326, 116, 45, 17, 7, 3, 2, 1, 1, 0]⟩,
   ⟨4, 9, 644, 8560, 34241, 31, 4, 65, 28, 8, 13, 10968064627597901824, 6334236216755945472, 9, 152, 30467, 6, 4,
    31028000, 3306500, 16, 14, 962, 992, 18122, 301500000, 20280000, 254760000000, 11347000000000,
    33800, 1660, 3321, 7428182, 61640, 37, 10000000, 54734, 650,
    [7800000, 6540000, 5180000, 3800000, 2560000, 1640000, 965000, 542000, 283000, 135000, 62500, 28600, 12200, 4620, 1690, 639, 238, 89, 34, 13, 6, 3, 2, 1, 1, 0]⟩,
   ⟨5, 13, 930, 11029, 49459, 33, 4, 74, 34, 7, 12, 11689014327728668672, 7026056613090557952, 8, 394, 91397, 8, 4,
    89258000, 4802900, 16, 14, 316, 658, 14309, 26980000, 1269000, 16025000000, 1025400000000,
    39800, 876, 3547, 6912072, 37887, 41, 100000000, 42256, 588,
    [88200000, 79900000, 68800000, 55600000, 41700000, 29000000, 18600000, 11600000, 6430000, 3280000, 1550000, 675000, 274000, 106000, 39700, 14300, 5750, 2270, 845, 279, 93, 32, 12, 5, 2, 1, 1, 0]⟩,
   ⟨6, 13, 886, 9899, 44116, 31, 4, 73, 34, 7, 12, 11787139460291362816, 7070154564686970880, 8, 244, 56316, 36, 4,
    30304000, 3273900, 16, 14, 985, 1002, 21359, 2005000000, 23190000, 291290000000, 16480000000000,
    25600, 1771, 3228, 7485217, 60188, 39, 100000000, 72263, 880,
    [80200000, 68500000, 56000000, 41500000, 28300000, 17500000, 10300000, 5710000, 3020000, 1530000, 733000, 306000, 117000, 45300, 16700, 5830, 1950, 627, 201, 65, 22, 8, 4, 2, 1, 1, 0]⟩,
   ⟨7, 17, 1216, 11682, 64677, 33, 4, 84, 40, 7, 11, 12024747997567057920, 7824074831132295168, 8, 312, 83235, 52, 4,
    55510000, 4324800, 16, 14, 526, 752, 18190, 183500000, 1321000, 16679000000, 1320600000000,
    22500, 1116, 2918, 6081834, 64523, 34, 1000000000, 67250, 940,
    [741000000, 616000000, 473000000, 343000000, 230000000, 145000000, 82100000, 44200000, 22100000, 10100000, 4290000, 1700000, 626000, 228000, 78800, 26000, 8230, 2520, 751, 223, 68, 22, 8, 3, 2, 1, 1, 0]⟩,
   ⟨8, 17, 1057, 12944, 51778, 44, 3, 77, 34, 9, 11, 9504969658431832064, 7317127842129379328, 11, 799, 187235, 337, 4,
    30006000, 3249700, 16, 14, 995, 1009, 24235, 18090000000, 26060000, 327320000000, 23203000000000,
    20600, 1718, 3277, 7574822, 45246, 38, 1000000000, 89884, 1069,
    [856000000, 755000000, 627000000, 489000000, 354000000, 237000000, 145000000, 78600000, 39700000, 19400000, 8940000, 3860000, 1570000, 596000, 221000, 76700, 25400, 7500, 2140, 637, 191, 52, 16, 6, 3, 1, 1, 0]⟩]
def Row.find (n : ℕ) : Option Row := rows.find? (·.number = n)
def G : ℕ := 523776
namespace Row
variable (ρ : Row)
def dA : ℕ := G / ρ.L
def dB : ℕ := ρ.dA / ρ.L'
def encA (v : List ℕ) : Bytes := bitsToBytes (v.flatMap fun x => integerToBits (x / ρ.L) 4) ++ enc ρ.L (v.map (· % ρ.L))
def encB (v : List ℕ) : Bytes := enc ρ.L'' v
def lenA : ℕ := 768 + encLen ρ.L 1536
def lenB : ℕ := encLen ρ.L'' (6 * ρ.m)
def decA : Bytes → Option (List ℕ) := decode (fun v => v.length = 1536 ∧ ∀ x ∈ v, x < 16 * ρ.L) ρ.encA
def decB : Bytes → Option (List ℕ) := decode (fun v => v.length = 6 * ρ.m ∧ ∀ x ∈ v, x < ρ.L'') ρ.encB
end Row
end Refine.RimeCapped
