import Refine.RimeCappedLevers.Statement.World
/-! # Earned responses: hashes, rows, encodings and nonces

The files World, Tests, File, Public, Session and Coordinator write sections 2 to 4 and 8 of specs/rime-earned.md as functions on
bytes and integers, in the order and in the names of that file. Where it names no kind of refusal, the kind is that of the
crate. That file lists changes to specs/rime-capped.md (the first file), specs/rime-capped-any.md (the second) and specs/rime-capped-levers.md (the third). So a
name that this folder does not define is that of Refine.RimeCapped.Statement,
but for Size (Refine.RimeCappedAny) and steps, grid, wide, tri, place, Rate and the parts of a file (Refine.RimeCappedLevers). This
file holds sections 2 and 3 and the nonces of section 4. A vector is a function from the place p to the coefficient p mod 256 of polynomial p / 256. Row 0 has the
places below 256, and the scored rows have the places from 256 on. Integers are exact: nothing here wraps. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
open Rime (ascii)
open Rime.Lemmas.Sampler (blk)
open RimeCappedAny (Size)

/-- Why a step refuses. -/
inductive Why | malformed | coordinator | party (j : ℕ) | nobody | stale | waited | fault | check | refused
def need (p : Prop) (w : Why) : Except Why Unit := if p then .ok () else .error w
/-- The value, or a refusal for the reason w. -/
def must {α : Type} (w : Why) : Option α → Except Why α | some x => .ok x | none => .error w
/-- A failed test names the least party from 1 to T that fails it. -/
def blame (T : ℕ) (passes : ℕ → Prop) : Except Why Unit :=
  match (List.range' 1 T).find? (¬ passes ·) with | some j => .error (.party j) | none => .ok ()

/-! ## Hashes -/
/-- The outside functions of the first file, and cSHAKE256 under the labels of HW. The field stock is not read. -/
structure Fns extends RimeCapped.Fns where wide : (label input : Bytes) → ℕ → Fin 256
instance : Coe Fns RimeCapped.Fns := ⟨Fns.toFns⟩
namespace Fns
variable (φ : Fns)
def H (tag : String) (parts : List Bytes) (size := 64) : Bytes := first (φ.labelled (ascii ("rime-earned/" ++ tag)) (framed parts)) size
def HR (P : Params) (tag : String) (parts : List Bytes) (size := 64) : Bytes :=
  φ.headed ((if P.k = 6 then "rime/earned-65/" else "rime/earned-87/") ++ tag) parts size
/-- The stream of HW, on the parts one after the other. -/
def flow (tag : String) (parts : List Bytes) : ℕ → Fin 256 := φ.wide (ascii ("rime-wider/" ++ tag)) parts.flatten
def HW (tag : String) (parts : List Bytes) (size := 64) : Bytes := first (φ.flow tag parts) size
/-- Bytes. The uses are FIRST = 1, COARSE = 2, FINE = 3 and COIN = 4. -/
def stream (tk : Bytes) (use j r s size : ℕ) : Bytes := φ.H "draw" [tk, le 1 use, le 2 j, le 2 r, le 1 s] size
/-- SampleInBall on at most 256 bytes. -/
def ball (P : Params) (ctilde : Bytes) : Option R := sampleInBall P ⟨φ.shake, φ.shake⟩ Mldsa.used ctilde
end Fns

/-! ## Rows -/
inductive Kind | fixed | pieces | groups deriving DecidableEq
/-- The integers of the third file, then the kind, the format P and the new ones. X1 and X2 hold R1 and R2, P1 and P2 hold X1 and
X2, and peak holds pk. The fields ns, f1, f2, Qa, Q, B1 and B2 of the first file are zero and are not read. -/
structure Row extends levered : RimeCappedLevers.Row where
  (kind : Kind) (P : Params) (h nl peak sq D C P1 P2 gam : ℕ) (sizes : List Size)
instance : Coe Row RimeCapped.Row := ⟨(·.toRow)⟩
/-- A row from its 49 integers in the order of Tables 4 to 8, its counts and its sizes. -/
def row (v counts : List ℕ) (sizes : List Size := []) : Row :=
  { number := v[0]!, kind := match v[1]! with | 1 => .fixed | 2 => .pieces | _ => .groups, P := if v[2]! = 65 then ml65 else ml87
    T := v[3]!, N := v[4]!, h := v[5]!, b1 := v[6]!, bW := v[7]!, bA := v[8]!, bB := v[9]!, L0 := v[10]!, L := v[11]!, L' := v[12]!
    L'' := v[13]!, m := v[14]!, hW := v[15]!, hA := v[16]!, hB := v[17]!, cW := v[18]!, cA := v[19]!, cB := v[20]!, d0 := v[21]!
    cap := v[22]!, S0 := v[23]!, ng := v[24]!, nk := v[25]!, nl := v[26]!, peak := v[27]!, sq := v[28]!, K := v[29]!, D := v[30]!
    C := v[31]!, lm := v[32]!, X1 := v[33]!, X2 := v[34]!, P1 := v[35]!, P2 := v[36]!, gam := v[37]!, nb1 := v[38]!, nb2 := v[39]!
    chi := v[40]!, a1 := v[41]!, a2 := v[42]!, nr := v[43]!, fm := v[44]!, fe := v[45]!, nc := v[46]!, lv := v[47]!, dl := v[48]!
    counts := counts, sizes := sizes, ns := 0, f1 := 0, f2 := 0, Qa := 0, Q := 0, B1 := 0, B2 := 0 }
def rows : List Row :=
  [row [1, 1, 65, 9, 9, 0, 614, 2342, 6185, 22439, 16, 24, 4, 58, 34,
      8, 7, 12, 11114667304062137285, 12030563480259192664, 6739498861050102903,
      4, 300, 80714, 4, 3, 1024, 55296, 1152, 9, 19, 304, 21866,
      28296000, 3107300, 0, 0, 0, 16, 14,
      71300, 3380, 4439, 11564189, 50501, 47, 1000000000, 41171, 363]
    [570000000, 451000000, 339000000, 238000000, 160000000, 99300000, 59200000, 32800000, 17300000, 8490000, 3980000, 1750000, 728000, 285000, 106000, 37100, 12200, 3960, 1160, 344, 96, 25, 7, 2, 0],
   row [2, 1, 65, 13, 13, 0, 808, 3383, 8103, 27020, 22, 31, 3, 58, 34,
      9, 8, 11, 9718365657980595992, 10672436395162161442, 7765183326587533556,
      6, 500, 123712, 10, 7, 2048, 55296, 1152, 68, 121, 1936, 24077,
      28296000, 3107300, 0, 0, 0, 16, 14,
      58300, 3637, 4651, 12242714, 34918, 48, 1000000000, 53318, 458]
    [566000000, 445000000, 332000000, 233000000, 155000000, 95900000, 56400000, 31100000, 16300000, 7910000, 3660000, 1590000, 654000, 254000, 93100, 32400, 10600, 3330, 970, 289, 79, 21, 5, 1, 0],
   row [5, 2, 65, 7, 10, 0, 477, 1822, 4363, 17453, 16, 22, 3, 44, 34,
      9, 8, 10, 9806561335465988027, 11033449601269437056, 8496332006061200525,
      4, 200, 51549, 10, 7, 2048, 55296, 1152, 9, 19, 304, 27846,
      52499738, 5765212, 28296000, 3107300, 1286, 16, 14,
      54200, 3703, 4594, 13155577, 36197, 53, 50000000, 61644, 552]
    [30500000, 24700000, 18800000, 13700000, 9310000, 6020000, 3660000, 2120000, 1160000, 595000, 291000, 135000, 58900, 24500, 9650, 3630, 1300, 437, 144, 44, 14, 4, 2, 1, 0]
    [⟨1, 5141, [556]⟩, ⟨2, 3872, [492, 123]⟩, ⟨3, 4996, [321, 20, 26]⟩],
   row [9, 1, 87, 17, 17, 0, 1342, 4424, 10596, 46729, 22, 32, 4, 85, 41,
      8, 7, 12, 11109871201003877046, 11813572292661208070, 7059923141947239968,
      6, 550, 206133, 8, 7, 1024, 67968, 1740, 12, 25, 400, 12637,
      1048580, 460926, 0, 0, 0, 13, 13,
      176800, 834, 4069, 10199063, 37031, 47, 100000000, 14626, 148]
    [57800000, 45900000, 34700000, 24600000, 16500000, 10400000, 6180000, 3460000, 1830000, 913000, 430000, 192000, 80400, 32000, 12100, 4350, 1480, 475, 145, 44, 12, 3, 1, 0],
   row [10, 1, 87, 17, 17, 0, 1413, 4424, 10596, 51778, 22, 32, 4, 85, 41,
      8, 7, 11, 11109871201003877046, 11813572292661208070, 7327520614647564008,
      6, 550, 206133, 1, 1, 512, 67968, 1740, 5, 9, 144, 8874,
      513807, 212341, 0, 0, 0, 13, 12,
      338500, 824, 3759, 9518854, 42767, 44, 100000000, 7128, 74]
    [58000000, 46200000, 35000000, 25000000, 16900000, 10800000, 6440000, 3650000, 1960000, 990000, 472000, 215000, 92400, 37800, 14600, 5390, 1910, 632, 206, 64, 19, 5, 2, 0],
   row [12, 2, 87, 13, 19, 0, 1027, 4725, 9899, 32412, 22, 31, 3, 52, 34,
      7, 7, 10, 11478657306670185712, 11787139460291381734, 8538494251160192282,
      6, 500, 178208, 5, 4, 4096, 60416, 1570, 10, 21, 336, 15370,
      1144718, 473078, 513807, 212341, 2572, 0, 0,
      258500, 0, 0, 0, 33275, 343, 0, 0, 0]
    [0]
    [⟨1, 14260, [298]⟩, ⟨2, 18612, [150, 37]⟩, ⟨3, 76109, [31, 2, 3]⟩, ⟨4, 61799, [32, 1, 0, 1]⟩, ⟨5, 46669, [38, 1, 0, 0, 0]⟩, ⟨6, 16589, [103, 1, 0, 0, 0, 0]⟩],
   row [13, 3, 87, 13, 19, 3, 976, 4725, 8934, 32412, 22, 31, 3, 56, 34,
      7, 8, 10, 11478657306670185712, 11203707598479161603, 8361180529101968256,
      6, 500, 178208, 5, 4, 4096, 60416, 1570, 16, 30, 480, 17148,
      1510579, 624270, 700, 450, 0, 0, 0,
      202600, 0, 0, 0, 63648, 336, 0, 0, 0]
    [0],
   row [14, 3, 87, 17, 25, 5, 1342, 4424, 10596, 38619, 22, 32, 4, 84, 41,
      8, 7, 12, 11109871201003877046, 11813572292661208070, 6625355820371262278,
      6, 550, 206133, 5, 4, 4096, 60416, 1570, 60, 115, 1840, 18264,
      1406277, 581166, 700, 450, 0, 0, 0,
      178100, 0, 0, 0, 59399, 349, 0, 0, 0]
    [0],
   row [17, 3, 87, 17, 25, 3, 1216, 4424, 10596, 38619, 22, 32, 4, 81, 34,
      8, 7, 12, 11109871201003877046, 11813572292661208070, 6625355820371262278,
      6, 550, 206133, 4, 3, 4096, 60416, 1570, 129, 196, 3136, 20193,
      1849175, 764200, 700, 450, 0, 0, 0,
      139600, 0, 0, 0, 41079, 336, 0, 0, 0]
    [0]]
namespace Row
def find (n : ℕ) : Option Row := rows.find? (·.number = n)
variable (ρ : Row)
/-- The polynomials of both parts, the places of an image, and the refined places. -/
abbrev l : ℕ := ρ.P.l
abbrev k : ℕ := ρ.P.k
def nP : ℕ := 256 * ρ.k
def nR : ℕ := (ρ.k - 1) * ρ.m
/-- The number of the party at bit 0 of a set, and the bytes of the set in Open and of a tag. -/
def base : ℕ := if ρ.kind = .groups then 0 else 1
def setLen : ℕ := if ρ.kind = .fixed then 0 else 8
def tagLen : ℕ := if ρ.kind = .fixed then 0 else 32
/-- The least common multiple of 1 to n. -/
def lcmTo (n : ℕ) : ℕ := (List.range' 1 n).foldl Nat.lcm 1
def odd : ℕ := let n := lcmTo (min ρ.T (ρ.N - ρ.T + 1)); n / n.gcd (2 ^ n)
def den : ℕ := match ρ.kind with | .fixed => 1 | .pieces => 2 ^ 12 * ρ.odd | .groups => lcmTo (ρ.N - ρ.T + 1)
def record : Bytes := List.flatMap (le 8) <|
  [ρ.number, match ρ.kind with | .fixed => 1 | .pieces => 2 | .groups => 3, if ρ.k = 6 then 65 else 87, ρ.T, ρ.N, ρ.h, ρ.b1, ρ.bW,
    ρ.bA, ρ.bB, ρ.L0, ρ.L, ρ.L', ρ.L'', ρ.m, ρ.hW, ρ.hA, ρ.hB, ρ.cW, ρ.cA, ρ.cB, ρ.d0, ρ.cap, ρ.S0, ρ.ng, ρ.nk, ρ.nl, ρ.peak, ρ.sq,
    ρ.K, ρ.D, ρ.C, ρ.lm, ρ.X1, ρ.X2, ρ.P1, ρ.P2, ρ.gam, ρ.nb1, ρ.nb2, ρ.chi, ρ.a1, ρ.a2, ρ.nr, ρ.fm, ρ.fe, ρ.nc, ρ.lv, ρ.dl,
    ρ.counts.length] ++ ρ.counts ++ ρ.sizes.flatMap fun s => s.k :: s.v :: s.w
def digest (φ : Fns) : Bytes := φ.H "row" [ρ.record]
def encA (v : List ℕ) : Bytes := bitsToBytes (v.zipIdx.flatMap fun (x, p) => integerToBits (x / ρ.steps p) 4) ++
  enc ρ.L0 ((v.take 256).map (· % ρ.L0)) ++ enc ρ.L ((v.drop 256).map (· % ρ.L))
def lenA : ℕ := ρ.nP / 2 + encLen ρ.L0 256 + encLen ρ.L (ρ.nP - 256)
def lenB : ℕ := encLen ρ.L'' ρ.nR
def decA : Bytes → Option (List ℕ) := decode (fun v => v.length = ρ.nP ∧ ∀ p < ρ.nP, v[p]! < 16 * ρ.steps p) ρ.encA
def decB : Bytes → Option (List ℕ) := decode (fun v => v.length = ρ.nR ∧ ∀ x ∈ v, x < ρ.L'') ρ.encB
/-- The parties of a set, in rising order. -/
def members (set : ℕ) : List ℕ := ((List.range 64).filter set.testBit).map (· + ρ.base)
/-- The set has T parties among the N. -/
def Quorum (set : ℕ) : Prop := set < 2 ^ ρ.N ∧ (ρ.members set).length = ρ.T
end Row

/-! ## Nonces -/
abbrev Matrix (P : Params) := Vector (Vector Rq P.l) P.k
/-- A v mod q, on the first l polynomials of v, for A as ExpandA gives it. -/
def Matrix.times {P : Params} (A : Matrix P) (v : ℕ → ℤ) : Vector Rq P.k := (matrixVectorNTT A ((modq (polys P.l v)).map ntt)).map intt
/-- The words that First reads. Bit i of word x is bit x of string i, and the rule on 4 l lanes is that of Refine.Gauss. Here and in the samplers of keys, blk
builds its alias table in a loop that ends with a table at each variance of the rows (Refine.Gauss.blk_table). -/
def Row.words (ρ : Row) : ℕ := Gauss.words (2 ^ 40, ρ.b1) ρ.l
def Row.First (ρ : Row) (b : Bytes) : Option (ℕ → ℤ) :=
  let X (i x : ℕ) : Bool := decide (x < ρ.words) && (num b (8 * x) 8).testBit i; let B := blk (2 ^ 40) ρ.b1
  if Gauss.fails ρ.l 0 X B B then none else some fun p => Gauss.first ρ.l 0 X B (p / 256) (p % 256)
variable (φ : Fns) (ρ : Row) (A : Matrix ρ.P) (tk : Bytes) (j : ℕ)
/-- Draw number r of Nonce. -/
def draw (r : ℕ) : Option Nonce := do
  let y ← ρ.First (φ.stream tk 1 j r 0 (8 * ρ.words)); let u := entries (A.times y)
  let k ← every ρ.nP fun p => (ρ.grid p).coarse.round (u p) (num (φ.stream tk 2 j r (p / 256) 3072) (12 * (p % 256)) 12)
  pure ⟨y, k, fun p => (ρ.grid p).gA (k p) - u p⟩
def nonce : Option Nonce := (List.range 1024).findSome? (draw φ ρ A tk j)
/-- Finer on the places I: the differences r by the number of the place in I, and the noise, if no Round fails. -/
def finer (x : Nonce) (I : List ℕ) : Option ((ℕ → ℤ) × (ℕ → ℤ)) := do
  let y ← every I.length fun i => ρ.finerAt (x.k I[i]!) (x.n I[i]!) (num (φ.stream tk 3 j 0 0 (12 * ρ.nR)) (12 * i) 12)
  pure (fun i => (y i).1, fun p => if p ∈ I then (y (I.idxOf p)).2 else x.n p)
end Refine.RimeEarned
