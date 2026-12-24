import Rime.Mldsa87.Model.Functions
import Rime.Model.Protocol
/-! # The masked form at ML-DSA-87: rows and functions

A row of parameters, cells and the opened sum, the key check, and Steer with its eight candidates, at the constants of
ML-DSA-87. The conventions are those of Rime.Mldsa87.Model.Functions. The masked signer commits by cellOf and opens by
openSum, and it does not read unwrap or dec. -/
namespace Rime.Mldsa87.MaskedForm
open Finset
open Common (q Fq Vec Bytes Out Prog each take scale)

/-- One row of the parameter table: the threshold t, the number of parties n, the law of pieces, the number K of attempts,
the variance V, hid (hidden), lnMZ (the integer Z ln M), and nom, tilt, off and nb of the key check. -/
structure Row where (t n : ℕ) (dist : PieceDist) (K V hidden lnMZ nom tilt : ℕ) (off : ℤ) (nb : ℕ)
/-- L of the specification: the least common multiple of 1 to min(t, n - t + 1). -/
def Row.L (r : Row) : ℕ := (List.range' 1 (min r.t (r.n - r.t + 1))).foldl Nat.lcm 1
/-- Z = 64 L² V of the specification. -/
def Row.Z (r : Row) : ℕ := 64 * r.L ^ 2 * r.V

/-- Ten bits for each of the 2,048 coefficients of an image. -/
abbrev High := Vec 8 (Fin 1024)
/-- The number of bits of 1023 t, which holds a sum of t values of ten bits. It is ten at t = 1. -/
def bits (t : ℕ) : ℕ := (1023 * t).size
/-- Values mod 2^b for each coefficient, with b = bits t. With t = 1 these are cells, which add mod 1,024. -/
abbrev Wrap (t : ℕ) := Vec 8 (ZMod (2 ^ bits t))
def High.wrap {t : ℕ} (h : High) : Wrap t := fun i => ((h i).val : ℕ)
/-- The values as ten-bit values, if each is below 1,024. -/
def unwrap {t : ℕ} (x : Wrap t) : Option High :=
  if ∀ i, (x i).val < 1024 then some fun i => .ofNat _ (x i).val else none
/-- A sum of t high parts, read back with the middles of their intervals. -/
def dec (t : ℕ) (x : Wrap t) : Vec 8 Fq := fun i => ((x i).val * 2 ^ 13 + t * 2 ^ 12 : ℕ)
/-- Cell(w) of the specification: (w + (w >> 10)) >> 13 for each coefficient, one of 1,024 cells of nearly equal size. -/
def cellOf (w : Vec 8 Fq) : High := fun i => .ofNat _ (((w i).val + (w i).val / 2 ^ 10) / 2 ^ 13)
/-- Open of the specification: ((2x + T) q >> 11) mod q for each coefficient, where x is the sum of the cells mod 1,024
after the pads are taken off. -/
def openSum (t : ℕ) (x : Wrap 1) : Vec 8 Fq := fun i => ((2 * (x i).val + t) * q / 2 ^ 11 : ℕ)

/-- CUT[k - 2] of the specification, for k = 2 to 60. -/
def cut (k : ℕ) : ℤ := [738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476, 469, 463, 457, 451,
  445, 439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392, 388, 384, 380, 377, 373, 369, 366, 362, 359, 356, 352, 349,
  346, 343, 340, 337, 334, 331, 328, 325, 322, 320, 317, 314, 312, 309, 306].getD (k - 2) 0
/-- Psi of the specification. -/
def psi (u : ℤ) : ℤ :=
  let x := u * u / 2 ^ 30 + 1
  (List.range 24).foldl (fun p i => let j : ℤ := 24 - i
    2 ^ 30 + (x * p / 2 ^ 30 + 1) * (2 ^ 40 / ((2 * j + 1) * (2 * j + 2)) + 1) / 2 ^ 40 + 1) (2 * 2 ^ 30)
/-- g + g* for g = v[1] X + ... + v[127] X^127, if v[0] = 0. -/
def mirror (v : Vector ℤ 128) : Vector ℤ 256 := .ofFn fun m =>
  if h : m.val < 128 then v[m.val] else if h' : 128 < m.val then -v[256 - m.val] else 0
/-- Coefficients 0 to 127 of f f. -/
def squared (f : Vector ℤ 256) : Vector ℤ 128 := .ofFn fun m => times (f[·]) (f[·]) (m.castLE (by decide))
/-- Turn k of the loop of LogMGF, on the vector a, the bound and a flag. Where the specification fails, the step clears
the flag and goes on with values cut to their range. -/
def mgfStep (s : Vector ℤ 128 × ℤ × Bool) (k : ℕ) : Vector ℤ 128 × ℤ × Bool :=
  let v : Vector ℤ 128 := .ofFn fun m => if m = 0 then 0 else max (-2 ^ 27) (min s.1[m] (2 ^ 27))
  let sq := squared (mirror v)
  let c : ℤ := 2 * (sq[0].toNat / 255).sqrt * cut k / 2 ^ 8
  let u := (k - 1 : ℤ) * c + 2 * ∑ m ∈ (univ : Finset (Fin 128)).erase 0, max (2 * |v[m]| - c) 0
  let sc := 2 * psi (min u (8 * 2 ^ 30)) * (2 ^ 40 / (257 - k) + 1) / 2 ^ 40 + 1
  (.ofFn fun m => if m = 0 then 0 else v[m] + sc * sq[m] / 2 ^ 60, s.2.1 + (k - 1 : ℤ) * (sc * sq[0] / 2 ^ 60 + 1),
    s.2.2 && (List.finRange 128).all (fun m => m = 0 ∨ |s.1[m]| ≤ 2 ^ 27) && decide (u ≤ 8 * 2 ^ 30))
/-- LogMGF of the specification, for k = 60 down to 2: the bound, and whether no turn failed. -/
def logMgf (a : Vector ℤ 128) : ℤ × Bool := ((List.range 59).map (60 - ·) |>.foldl mgfStep (a, 0, true)).2
/-- Lines 4 to 6 of KeyCheck, on the scaled autocorrelation un, where lam is the row's tilt. -/
def spread (lam : ℕ) (off : ℤ) (un : Vector ℤ 128) : Bool :=
  let mean : ℤ := 60 * un[0] / 2 ^ 10 + 1
  let room : ℤ := 5 * 2 ^ 30 - mean
  let rest : ℤ := ∑ m ∈ (univ : Finset (Fin 128)).erase 0, un[m] ^ 2
  let r := logMgf (.ofFn fun m => lam * un[m] / 2 ^ 10)
  r.2 && decide (off + lam * mean + r.1 ≤ 0) && decide (2 * 208860 * rest / (2 ^ 20 : ℤ) < room * room)
/-- KeyCheck of the specification, with the row's nb, nom, tilt (lam) and off: a range check on the integer share, then a
bound on the length of c ŝ at the worst challenge and on average over challenges. -/
def keyCheck (nb nom lam : ℕ) (off : ℤ) (N : Pair) : Bool :=
  decide ((∀ i, -2 ^ nb ≤ N.1 i ∧ N.1 i < 2 ^ nb) ∧ ∀ i, -2 ^ nb ≤ N.2 i ∧ N.2 i < 2 ^ nb) &&
    spread lam off (.ofFn fun m => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48)
/-- The test that decides at n = t whether a drawn piece is kept: a Gaussian piece must pass the key check, and a stock
piece is always kept. -/
def Row.keeps (ρ : Row) (N : Pair) : Bool := decide (ρ.dist = .uniform) || keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N

/-- What the first part of Steer gives: the offset, and for each of the eight choices the candidate w₁ and each
coefficient's signed distance o from the middle of its interval. -/
structure Cells where (shift : Fin 4096) (w1 : Fin 8 → Vec 8 (ZMod 16)) (o : Fin 8 → Vec 8 ℤ)
/-- near of the specification: the three places of largest |off|, in falling order of |off|, the lower place first at a
tie. -/
def nearest (off : Vec 8 ℤ) : List (Fin (8 * 256)) := ((List.finRange (8 * 256)).mergeSort fun p p' =>
  16384 - |off p| < 16384 - |off p'| ∨ 16384 - |off p| = 16384 - |off p'| ∧ p ≤ p').take 3
/-- The vector m of line 8 of Steer for one choice: 1 or -1, by the sign of off, at each near place whose bit is set, and
0 elsewhere. -/
def flip (near : List (Fin (8 * 256))) (off : Vec 8 ℤ) (m : Fin 8) (p : Fin (8 * 256)) : ℤ :=
  if ∃ e : Fin 3, m.val.testBit e ∧ near[e.val]? = some p then (if 0 ≤ off p then 1 else -1) else 0
/-- The first part of Steer, which reads the opened sum and the first two columns of A alone: the best offset and the
eight candidates. -/
def cells (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) : Cells :=
  let P := phases A W
  let κ := P.best hidden
  let v := Vector.ofFn fun p => (P.a κ p + P.b κ p + 2048).val
  let off : Vec 8 ℤ := fun p => 8 * ((v[p] % 4096 : ℕ) - 2048)
  let near := nearest off
  ⟨κ, fun m p => (v[p] / 4096 : ℕ) + flip near off m p, fun m p => off p - 32768 * flip near off m p⟩
/-- The filter of the specification, with the shape of an output of SampleInBall: coefficients in {-1, 0, 1}, 60 of them
nonzero, and the squares of coefficients 1 to 127 of c c* sum to at most 3,042. The test of the weight refuses a
challenge whose 256 bytes ran out. -/
def admissible (c : Challenge) : Bool :=
  decide (∀ k, |c k| ≤ 1) && decide (#{k | c k ≠ 0} = 60) &&
    decide (∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times c (conj c) m ^ 2 ≤ 3042)
/-- The second part of Steer: among the eight candidates whose challenge passes the filter, the first of least score, or
none. It reads the low part t₀ of the key t. -/
def choose (hidden : ℕ) (t : Vec 8 Fq) (C : Cells) (c : Fin 8 → Challenge) : Option (Fin 8) :=
  let T0 := Vector.ofFn fun p => ((Standards.Fips204.Power2Round (t p)).2 * 2 ^ 19 + q / 2) / q
  let r2 : ℤ := (hidden * 24 / 10 * 2 ^ 19 / q : ℕ)
  let score := Vector.ofFn fun m : Fin 8 => ∑ p,
    let x := (C.o m p + scale (n := 8) (c m) (T0[·]) p + 32768) % 2 ^ 16 - 32768
    let d := 16384 - |x|
    let g := max (r2 - |d|) 0 / 4
    if 0 ≤ d then g ^ 2 else 2 * (r2 / 4) ^ 2 - g ^ 2
  least ((List.finRange 8).filter fun m => admissible (c m)) (score[·])
/-- Steer of the specification under the key t, with sixteen calls of FIPS 204's hash: one at each of the eight challenge
inputs μ ‖ w₁, and one at each c̃. It gives the pick (the input, c̃ and c), or none if no challenge passes the filter. -/
def steer {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (t : Vec 8 Fq) (hidden : ℕ) (mu : Bytes)
    (W : Vec 8 Fq) : Prog Q R (Option Pick) := do
  let C := cells A hidden W
  let ct ← each 8 fun j => take 64 <$> hash (mu ++ w1Encode (C.w1 j)); let c ← each 8 fun j => sampleInBall <$> hash (ct j)
  pure ((choose hidden t C c).map fun j => ⟨mu ++ w1Encode (C.w1 j), ct j, c j⟩)
end Rime.Mldsa87.MaskedForm
