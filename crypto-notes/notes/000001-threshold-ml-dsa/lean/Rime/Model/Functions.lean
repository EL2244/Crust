import Common.Tools.Norm
import Rime.Model.Sampler
/-! # Rime: the functions that draw nothing

The functions of the specification that call no oracle: cells and the opened sum, the sampler of nonces and Gaussian
pieces, the draw of a stock piece, pair masks, the key check, the accept test, Steer's offset and choice, and Combine,
with the byte types that they read. Integers are unbounded and division rounds down at a positive divisor, as in the
specification's pseudocode. Byte encodings of values and constant time lie outside the model. Vectors are held flat,
as stacked vectors of 1,280 and 1,536 coefficients. -/
open Rime.Lemmas.Sampler
namespace Rime
open Finset
open Common (q Fq Vec Mat Pair Bytes Sig scale centred size high useHint part)

abbrev B (n : ℕ) := Fin n → Fin 256
/-- A string of 64 bytes, such as a digest. -/
abbrev Dig := B 64
/-- A string of 48 bytes, such as a handle's fresh bytes or sd. -/
abbrev Seed := B 48
/-- A string of 32 bytes, such as a seed or a key of F. -/
abbrev Key := B 32
/-- The 136 bytes of one output of F. -/
abbrev Block := B 136
def xor {n : ℕ} (a b : B n) : B n := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (n := 8) (a i).2 (b i).2⟩
def le {n : ℕ} (x : B n) : ℕ := ∑ i, (x i).val * 256 ^ i.val
def B.slice {n : ℕ} (a m : ℕ) (x : B n) : B m := fun i => if h : a + i.val < n then x ⟨a + i.val, h⟩ else 0
def B.take {n : ℕ} (m : ℕ) (x : B n) : B m := B.slice 0 m x
def B.drop {n : ℕ} (a m : ℕ) (x : B n) : B m := B.slice a m x

/-- Ten bits for each of the 1,536 coefficients of an image: a cell, or a high part in the open form. -/
abbrev High := Vec 6 (Fin 1024)
def encodeHigh (w : Vec 6 Fq) : High := fun i => .ofNat _ ((w i).val / 2 ^ 13)
def decodeHigh (b : High) : Vec 6 Fq := fun i => ((b i).val * 2 ^ 13 + 2 ^ 12 : ℕ)
def bits (t : ℕ) : ℕ := (1023 * t).size
/-- Values mod 2^b for each coefficient, where 2^b exceeds the sum of t values of ten bits. With t = 1 these are cells,
which add mod 1,024. -/
abbrev Wrap (t : ℕ) := Vec 6 (ZMod (2 ^ bits t))
def High.wrap {t : ℕ} (h : High) : Wrap t := fun i => ((h i).val : ℕ)
def unwrap {t : ℕ} (x : Wrap t) : Option High :=
  if ∀ i, (x i).val < 1024 then some fun i => .ofNat _ (x i).val else none
def dec (t : ℕ) (x : Wrap t) : Vec 6 Fq := fun i => ((x i).val * 2 ^ 13 + t * 2 ^ 12 : ℕ)
/-- Cell(w) of the specification: (w + (w >> 10)) >> 13 for each coefficient, one of 1,024 cells of nearly equal size. -/
def cellOf (w : Vec 6 Fq) : High := fun i => .ofNat _ (((w i).val + (w i).val / 2 ^ 10) / 2 ^ 13)
/-- Open of the specification: ((2x + T) q >> 11) mod q for each coefficient, where x is the sum of the cells mod 1,024
after the pads are taken off. -/
def openSum (t : ℕ) (x : Wrap 1) : Vec 6 Fq := fun i => ((2 * (x i).val + t) * q / 2 ^ 11 : ℕ)
inductive Rounding | carry (t : ℕ) | cells (t : ℕ)
abbrev Rounding.Off : Rounding → Type | carry t => Wrap t | cells _ => Wrap 1
def Rounding.high : Rounding → Vec 6 Fq → High | carry _ => encodeHigh | cells _ => cellOf
def Rounding.sum : (r : Rounding) → r.Off → Vec 6 Fq → Vec 6 Fq
  | carry t, off, w => dec t (off + (encodeHigh w).wrap) | cells t, off, w => openSum t (off + (cellOf w).wrap)
abbrev Wide := Vec 6 (Fin (2 ^ 23))
def Wide.xor (a b : Wide) : Wide := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (a i).2 (b i).2⟩
def Wide.of (v : Vec 6 Fq) : Wide := fun i => .ofNat _ (v i).val
def Wide.read (x : Wide) : Option (Vec 6 Fq) := if ∀ i, (x i).val < q then some fun i => ((x i).val : ℕ) else none
/-- The 320 blocks of F that Sample reads for one vector: string i is blocks 5i to 5i + 4. -/
abbrev Strings := Fin 320 → Block
def Strings.bit (X : Strings) (i p : ℕ) : Bool :=
  if h : i < 64 ∧ p < 5440 then (X ⟨5 * i + p / 8 / 136, by omega⟩ ⟨p / 8 % 136, by omega⟩).val.testBit (p % 8) else false
/-- Sample of the specification, at the variances v1 and v2 as fractions: 2,816 integers close to discrete Gaussians with
no rejection loop. It gives none if four lanes of one string tie with a threshold. The loop that builds its table gives one
on any 256 weights of sum 2^104 with none negative (`alias_exact`). -/
def gaussianSample (v1 v2 : ℕ × ℕ) (X : Strings) : Option Pair :=
  let r := sampleVec (Strings.bit X) (blk v1.1 v1.2) (blk v2.1 v2.2)
  if r.2 then none else some (fun k => r.1.getD k 0, fun k => r.1.getD (1280 + k) 0)
def Strings.kept (X : Strings) (m : ℕ) : List ℕ :=
  ((List.range 4).flatMap fun b => List.ofFn (X (.ofNat _ (4 * m + b)))).flatMap (fun x => [x.val % 16, x.val / 16]) |>.filter (· < 9)
/-- The draw of a stock piece, as the specification's Piece does it: polynomial m keeps the first 256 half-bytes b under 9
of its four blocks, low half first, and takes the values 4 - b. It gives none if some polynomial keeps fewer. -/
def stockPiece (X : Strings) : Option Pair :=
  if ∀ m < 11, 256 ≤ (X.kept m).length then
    some (fun k => 4 - (X.kept (k.val / 256)).getD (k.val % 256) 0, fun k => 4 - (X.kept (5 + k.val / 256)).getD (k.val % 256) 0)
  else none
/-- The law of a piece: a discrete Gaussian with the variances v₁/256 and v₂/256 in its two parts, or stock, with
coefficients uniform in [-4, 4] as in a secret key of ML-DSA-65. -/
inductive PieceDist | gauss (v₁ v₂ : ℕ) | uniform deriving DecidableEq
def PieceDist.draw : PieceDist → Strings → Option Pair
  | gauss v₁ v₂ => gaussianSample (v₁, 256) (v₂, 256) | uniform => stockPiece
/-- Mask of the specification: value p is the 10-byte integer at offset 10 (p mod 13) of block p / 13, reduced mod q. -/
def maskOf (X : Fin 99 → Block) : Vec 5 Fq := fun p => (le (B.slice (10 * (p.val % 13)) 10 (X ⟨p / 13, by omega⟩)) : ℕ)

/-- One row of the parameter table: the threshold t, the number of parties n, the law of pieces, the number K of attempts,
the variance V, hid (hidden), lnMZ (the integer Z ln M), nom, tilt, off and nb of the key check. -/
structure Row where (t n : ℕ) (dist : PieceDist) (K V hidden lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ)
/-- L of the specification: the least common multiple of 1 to min(t, n - t + 1). -/
def Row.L (r : Row) : ℕ := (List.range' 1 (min r.t (r.n - r.t + 1))).foldl Nat.lcm 1
/-- Z = 64 L² V of the specification. -/
def Row.Z (r : Row) : ℕ := 64 * r.L ^ 2 * r.V
structure Place where (V lnMZ nom nb Qb Phi : ℕ)
def Place.Z (P : Place) : ℕ := 64 * P.V
def Place.printed (V L nom nb Qb Phi' : ℕ) : Place := ⟨V, L, nom, nb, Qb, 2 ^ 48 * Phi'⟩
structure Line where (t n : ℕ) (dist : PieceDist) (K hidden tilt : ℕ) (off : ℤ) (places : List Place)
def Line.place (l : Line) (j : ℕ) : Place := l.places.getD j (l.places.headD ⟨0, 0, 0, 0, 0, 0⟩)

/-- Scale of the specification: (x, 4x'). -/
def scaled (E : Pair) : Pair := (E.1, fun i => 4 * E.2 i)
abbrev Challenge := Fin 256 → ℤ
def times (a b : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
def conj (a : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then a 0 else -a (-m)
def cut (k : ℕ) : ℤ := [738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476, 469, 463, 457, 451,
  445, 439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392, 388, 384, 380, 377, 373, 369, 366, 362, 359, 356, 352, 349,
  346, 343, 340, 337].getD (k - 2) 0
def psi (u : ℤ) : ℤ :=
  let x := u * u / 2 ^ 30 + 1
  (List.range 24).foldl (fun p i => let j : ℤ := 24 - i
    2 ^ 30 + (x * p / 2 ^ 30 + 1) * (2 ^ 40 / ((2 * j + 1) * (2 * j + 2)) + 1) / 2 ^ 40 + 1) (2 * 2 ^ 30)
def mirror (v : Vector ℤ 128) : Vector ℤ 256 := .ofFn fun m =>
  if h : m.val < 128 then v[m.val] else if h' : 128 < m.val then -v[256 - m.val] else 0
def squared (f : Vector ℤ 256) : Vector ℤ 128 := .ofFn fun m => times (f[·]) (f[·]) (m.castLE (by decide))
def mgfStep (s : Vector ℤ 128 × ℤ × Bool) (k : ℕ) : Vector ℤ 128 × ℤ × Bool :=
  let v : Vector ℤ 128 := .ofFn fun m => if m = 0 then 0 else max (-2 ^ 27) (min s.1[m] (2 ^ 27))
  let sq := squared (mirror v)
  let c : ℤ := 2 * (sq[0].toNat / 255).sqrt * cut k / 2 ^ 8
  let u := (k - 1 : ℤ) * c + 2 * ∑ m ∈ (univ : Finset (Fin 128)).erase 0, max (2 * |v[m]| - c) 0
  let sc := 2 * psi (min u (8 * 2 ^ 30)) * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1
  (.ofFn fun m => if m = 0 then 0 else v[m] + sc * sq[m] / 2 ^ 60, s.2.1 + (k - 1 : ℤ) * (sc * sq[0] / 2 ^ 60 + 1),
    s.2.2 && (List.finRange 128).all (fun m => m = 0 ∨ |s.1[m]| ≤ 2 ^ 27) && decide (u ≤ 8 * 2 ^ 30))
def logMgf (a : Vector ℤ 128) : ℤ × Bool := ((List.range 48).map (49 - ·) |>.foldl mgfStep (a, 0, true)).2
def gram (N : Pair) (m : Fin 256) : ℤ :=
  ∑ l, times (part N.1 l) (conj (part N.1 l)) m + 2 * ∑ l, times (part N.2 l) (conj (part N.2 l)) m
def spread (lam : ℕ) (off : ℤ) (un : Vector ℤ 128) : Bool :=
  let mean : ℤ := 49 * un[0] / 2 ^ 10 + 1
  let room : ℤ := 4 * 2 ^ 30 - mean
  let rest : ℤ := ∑ m ∈ (univ : Finset (Fin 128)).erase 0, un[m] ^ 2
  let r := logMgf (.ofFn fun m => lam * un[m] / 2 ^ 10)
  r.2 && decide (off + lam * mean + r.1 ≤ 0) && decide (2 * 112896 * rest / (2 ^ 20 : ℤ) < room * room)
/-- KeyCheck of the specification, with the row's nb, nom, tilt and off: a range check on the integer share, then a bound
on the length of c ŝ at the worst challenge and on average over challenges. -/
def keyCheck (nb nom lam : ℕ) (off : ℤ) (N : Pair) : Bool :=
  decide ((∀ i, -2 ^ nb ≤ N.1 i ∧ N.1 i < 2 ^ nb) ∧ ∀ i, -2 ^ nb ≤ N.2 i ∧ N.2 i < 2 ^ nb) &&
    spread lam off (.ofFn fun m => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48)
/-- At n = t a Gaussian piece is kept only if the key check passes on it; a stock piece is always kept. -/
def Row.keeps (ρ : Row) (N : Pair) : Bool := decide (ρ.dist = .uniform) || keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N

def dot {n : ℕ} (u v : Fin n → ℤ) : ℤ := ∑ i, u i * v i
def energy (c : Challenge) (N : Pair) : ℤ := ∑ i, scale c N.1 i ^ 2 + 2 * ∑ i, scale c N.2 i ^ 2
def cross (c : Challenge) (N x : Pair) : ℤ := dot x.1 (scale c N.1) + 8 * dot x.2 (scale c N.2)
def powers (z n s : ℕ) : List ℤ :=
  let p := ((List.range' 1 8).foldl (fun (pu : ℤ × ℤ) (i : ℕ) => (pu.1 + -pu.2 / (z * i), -pu.2 / (z * i)))
    (2 ^ 256, 2 ^ 256)).1 - 32
  ((List.range n).foldl (fun (st : ℤ × List ℤ) _ => (st.1 * st.1 / 2 ^ 256, st.1 / 2 ^ s :: st.2)) (p, [])).2.reverse
/-- The accept test of the specification: e = 2L(⟨y, W₁⟩ + 8⟨y', W₂⟩) + |W₁|² + 2|W₂|² + lnMZ for W = c ŝ, and the test
accepts if e ≤ 0, or if coin m is below P[m] for every set bit m < 64 of e. It reads the 64 low bits of e, which is
all of e whenever e < 2^64. -/
def accept (Z D L : ℕ) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : Bool :=
  let E := 2 * D * cross c N x + energy c N + L
  let T := powers Z 64 192
  decide (E ≤ 0) || decide (∀ j : Fin 64, E.toNat.testBit j → le (u j) < T.getD j 0)
def expOf (T : List ℤ) (x : ℤ) : ℤ :=
  let x := (min x (2 ^ 80 - 1)).toNat
  (List.range 80).foldl (fun a j => if x.testBit j then a * T.getD j 0 / 2 ^ 96 else a) (2 ^ 96)
inductive Verdict | accept | excuse | mark deriving DecidableEq
def floorOn (P : Place) (E Q xi : ℤ) (U R : ℕ) : Verdict :=
  let T := powers (2 ^ 32 * P.Z) 80 160
  let fl : ℤ := 2 ^ 32 * P.Phi
  let r : ℤ := (2 ^ 65 * (P.Qb - Q) * P.Z).toNat.sqrt
  let a := expOf T (2 ^ 32 * E)
  let a' := expOf T (2 ^ 32 * (E + P.Qb - Q) + r * xi / 2 ^ 28 + 1)
  let gap := if fl ≤ a then a - min fl a' else max (a' - fl) 0
  if U < P.Phi then (if (P.Phi * (R + 1) : ℤ) ≤ 2 ^ 32 * a' then .accept else .mark)
  else if (2 ^ 64 - P.Phi) * (R + 1 : ℤ) ≤ 2 ^ 32 * gap then .accept else .excuse
def floorRule (P : Place) (c : Challenge) (N x : Pair) (xi : ℤ) (U R : ℕ) : Verdict :=
  floorOn P (2 * cross c N x + energy c N + P.lnMZ) (energy c N) xi U R
def dither (dv : Pair) (k : ℕ) : ℤ := 2 ^ 12 * dv.1 ⟨k % 1280, by omega⟩ + dv.2 ⟨k % 1280, by omega⟩

abbrev Phase := Vec 6 (ZMod (2 ^ 16))
def phase (w : Vec 6 Fq) : Phase := fun p => (((w p).val * 2 ^ 16 + q / 2) / q : ℕ)
def turn (P : Phase) (e : ℕ) : Phase := fun p =>
  let x := P (finProdFinEquiv (p.divNat, p.modNat - .ofNat 256 e))
  if (p.modNat.val < e % 256) != (256 ≤ e) then -x else x
def co (v : ZMod (2 ^ 16)) : ℕ := (v + 8).val / 16 % 256
def least {α : Type} (l : List α) (f : α → ℤ) : Option α :=
  l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) none
structure Cells where (shift : Fin 4096) (w1 : Fin 8 → Vec 6 (ZMod 16)) (o : Fin 8 → Vec 6 ℤ)
structure Phases where (w a0 a1 : Vector (ZMod (2 ^ 16)) (6 * 256))
def phases (A : Mat) (W : Vec 6 Fq) : Phases :=
  ⟨.ofFn (phase W), .ofFn (phase fun p => A p.divNat 0 p.modNat), .ofFn (phase fun p => A p.divNat 1 p.modNat)⟩
def Phases.a (P : Phases) (κ : Fin 4096) : Phase := fun p => P.w[p] + turn (P.a1[·]) (κ / 512) p
def Phases.b (P : Phases) (κ : Fin 4096) : Phase := turn (P.a0[·]) (κ % 512)
def Phases.best (P : Phases) (hidden : ℕ) : Fin 4096 :=
  let r1 : ℤ := (((hidden ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q : ℕ)
  let score := Vector.ofFn fun κ => ∑ p, let g : ℤ := (((co (P.a κ p) ^^^ 128) + co (P.b κ p)) % 256 : ℕ)
    max (r1 - |if g < 128 then g else g - 256|) 0 ^ 2
  (least (List.finRange 4096) (score[·])).getD 0
def nearest (off : Vec 6 ℤ) : List (Fin (6 * 256)) := ((List.finRange (6 * 256)).mergeSort fun p p' =>
  16384 - |off p| < 16384 - |off p'| ∨ 16384 - |off p| = 16384 - |off p'| ∧ p ≤ p').take 3
def flip (near : List (Fin (6 * 256))) (off : Vec 6 ℤ) (m : Fin 8) (p : Fin (6 * 256)) : ℤ :=
  if ∃ e : Fin 3, m.val.testBit e ∧ near[e.val]? = some p then (if 0 ≤ off p then 1 else -1) else 0
/-- Steer's first part, which reads the opened sum and the first two columns of A alone: the offset of least score among
4,096, and for each of eight choices the candidate w₁ and the signed distances from the centres of its intervals. -/
def cells (A : Mat) (hidden : ℕ) (W : Vec 6 Fq) : Cells :=
  let P := phases A W
  let κ := P.best hidden
  let v := Vector.ofFn fun p => (P.a κ p + P.b κ p + 2048).val
  let off : Vec 6 ℤ := fun p => 8 * ((v[p] % 4096 : ℕ) - 2048)
  let near := nearest off
  ⟨κ, fun m p => (v[p] / 4096 : ℕ) + flip near off m p, fun m p => off p - 32768 * flip near off m p⟩
/-- The filter of the specification, with the shape of an output of SampleInBall: coefficients in {-1, 0, 1}, 49 of them
nonzero, and the squares of coefficients 1 to 127 of c c* sum to at most 2,048. -/
def admissible (c : Challenge) : Bool :=
  decide (∀ k, |c k| ≤ 1) && decide (#{k | c k ≠ 0} = 49) &&
    decide (∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times c (conj c) m ^ 2 ≤ 2048)
/-- Steer's second part: among the eight candidates whose challenge passes the filter, the first of least score, or none. -/
def choose (hidden : ℕ) (t : Vec 6 Fq) (C : Cells) (c : Fin 8 → Challenge) : Option (Fin 8) :=
  let T0 := Vector.ofFn fun p => (Common.low t p * 2 ^ 19 + q / 2) / q
  let r2 : ℤ := (hidden * 24 / 10 * 2 ^ 19 / q : ℕ)
  let score := Vector.ofFn fun m : Fin 8 => ∑ p,
    let x := (C.o m p + scale (n := 6) (c m) (T0[·]) p + 32768) % 2 ^ 16 - 32768
    let d := 16384 - min |x| 32767
    let g := max (r2 - |d|) 0 / 4
    if 0 ≤ d then g ^ 2 else 2 * (r2 / 4) ^ 2 - g ^ 2
  least ((List.finRange 8).filter fun m => admissible (c m)) (score[·])
/-- The offset u = (X^(e mod 512), X^(e / 512), 0, 0, 0) of the specification. -/
def shiftOf (κ : Fin 4096) : Vec 5 Fq := fun p =>
  let mono (e : ℕ) : Fq := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (κ % 512) else if p.divNat = 1 then mono (κ / 512) else 0
/-- Combine of the specification, for the key t: the hint from the high bits of A z - 2^13 c t₁, and a signature if the
norm of z, the hint's check and its weight of at most 55 pass. -/
def combine (A : Mat) (t : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) (ct : Bytes) (c : Challenge) (z : Vec 5 Fq) : Option Sig :=
  let r := Vector.ofFn (A.app z - scale c fun i => ((high t i).val * 2 ^ 13 : Fq))
  let h : Vec 6 Bool := fun p => useHint false r[p] ≠ w1 p
  if size (centred z) < 524288 - 196 ∧ (∀ p, useHint (h p) r[p] = w1 p) ∧ #{p | h p} ≤ 55 then some ⟨ct, z, h⟩ else none

def left (K : ℕ) (pick : Key) : List (Fin (K + 4)) :=
  (List.range 4).foldl (fun idx m => idx.eraseIdx (le (B.slice (4 * m) 4 pick) % idx.length)) (List.finRange (K + 4))
def audited (K : ℕ) (pick : Key) : List (Fin (K + 4)) := (List.finRange (K + 4)).filter (· ∉ left K pick)
def live (K : ℕ) (pick : Key) (k : Fin K) : Fin (K + 4) := (left K pick).getD k 0
def short (P : Place) (z : Vec 5 ℤ) (res : Vec 6 ℤ) : Bool :=
  decide (size z ≤ (1058 * P.V).sqrt) && decide (size res ≤ (529 * P.V / 16).sqrt + 2 ^ 12)
def sumTest (P : Place) (answers : List (Challenge × Vec 5 ℤ × Vec 6 ℤ)) : Bool :=
  decide (∑ i, (answers.map fun a => scale (conj a.1) a.2.1 i).sum ^ 2 ≤ (75264 * answers.length * 32 * P.V : ℕ)) &&
  decide (∑ i, (answers.map fun a => scale (conj a.1) a.2.2 i).sum ^ 2 ≤ (90317 * answers.length * (P.V + 5592406) : ℕ))
end Rime
