import Graupel.Trace.Statement.Line
open Graupel.Proof.Noise
/-! # The last stage of a block as lists, and some numbers that the claims on noise read

The claims let a test outside Lean run `split`, `heads` and the sum of the one-hot vectors line by line, and compare some
weights and constants with those of the model. The definitions that they name stand in `Graupel/Statement/Circuit`, in the
files `LastStage`, `NoiseBounds`, `Steps` and `Follows`.
- A line forms one pair from earlier pairs. `Solved` says that each list can be run, and `Listed` says that five written
  lists give the strands, the heads, the sum of the one-hot vectors and two products with dual elements.
- `Digests` and `Weighed` state the digests of the lists, of the numbers and of four families of weights. `Meant` says what
  the numbers mean that are written out here.

Limits. No claim speaks of code, a size, a noise bound or a block that passes, and none leads from these lists to
`Made`, the relation that the premise on the evaluator reads. `Listed` holds for each function in the place of the key
switch, so it says nothing of the level, the special primes or the rounding that `Rounds` asks of a switch. Left out of
the lists: `dot`, and the signs, the shift by X ^ (-32 k) and the added constant by which `ctL` and `ctB` join the parts;
`dual` and `folded` on coefficients; and the rules that carry a noise bound, of which `bounds` holds eight constants. A
test has to write these from their definitions, and no digest covers a slip in them. -/
noncomputable section
namespace Graupel.Trace.Last
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Name
open Graupel (RQ)
open Graupel.RingOk (X)

/-! ## Lines -/
/-- The weights of a read-out: 1 on all rows, 1 on row 0, a head, or a one-hot vector. -/
inductive Read | all | zero | head (k : Fin 7) | hot (k : Fin 7)
def Read.weights : Read → Weights | all => 1 | zero => rowZero | head k => headWeights k | hot k => hotWeights k
inductive Line
  | input (i : ℕ) | dual (x : ℕ) (w : Read) (gain : ℕ) | turn (x : ℕ) (n : Name) | add (x y : ℕ) | sub (x y : ℕ)
  | power (x s : ℕ) | root (x s : ℕ)
/-- dual is the product by the dual element of the weights w over the gain, turn is one key switch, power is the product
by X ^ s, and root is the product by ζ₅ ^ s. -/
def Line.value (sw : Switch) (ins v : ℕ → RingSk × RingSk) : Line → RingSk × RingSk
  | input i => ins i | dual x w gain => scaled w.weights gain (v x) | turn x n => sw n (v x)
  | add x y => v x + v y | sub x y => v x - v y | power x s => RingSk.ofOk X ^ s • v x | root x s => RingSk.zeta5 ^ s • v x
/-- The lines that a line reads. -/
def Line.reads : Line → List ℕ
  | input _ => [] | dual x .. | turn x _ | power x _ | root x _ => [x] | add x y | sub x y => [x, y]
/-- The pairs v follow the list from the line n on, with the switch sw and the inputs ins. -/
def Obeys (sw : Switch) (ins v : ℕ → RingSk × RingSk) : ℕ → List Line → Prop
  | _, [] => True
  | n, c :: l => v n = c.value sw ins v ∧ Obeys sw ins v (n + 1) l
/-- The trace over the four maps of ζ₅ of m times a pair. -/
def fold (m : Zeta5) (c : RingSk × RingSk) : RQ × RQ := (folded (five m) c.1, folded (five m) c.2)

def splitLines : List Line := [
  .input 0, .turn 0 (rs 8), .add 0 1, .turn 2 (gol 1), .turn 2 (gol 2), .turn 2 (gol 3), .turn 2 (gol 4), .add 2 3,
  .add 7 4, .add 8 5, .add 9 6, .turn 10 (gol 5), .add 10 11, .turn 12 z2, .turn 12 z4, .add 12 13, .add 15 14,
  .turn 16 frob, .add 16 17, .turn 18 (rs 6), .add 18 19, .sub 16 17, .turn 21 (rs 6), .sub 21 22, .power 23 511,
  .turn 20 (rs 5), .add 20 25, .sub 20 25, .power 27 510, .turn 24 (rs 5), .add 24 29, .sub 24 29, .power 31 510,
  .turn 26 (rs 4), .add 26 33, .sub 26 33, .power 35 508, .turn 30 (rs 4), .add 30 37, .sub 30 37, .power 39 508,
  .turn 28 (rs 4), .add 28 41, .sub 28 41, .power 43 508, .turn 32 (rs 4), .add 32 45, .sub 32 45, .power 47 508,
  .turn 34 (rs 3), .add 34 49, .sub 34 49, .power 51 504, .turn 38 (rs 3), .add 38 53, .sub 38 53, .power 55 504,
  .turn 42 (rs 3), .add 42 57, .sub 42 57, .power 59 504, .turn 46 (rs 3), .add 46 61, .sub 46 61, .power 63 504,
  .turn 36 (rs 3), .add 36 65, .sub 36 65, .power 67 504, .turn 40 (rs 3), .add 40 69, .sub 40 69, .power 71 504,
  .turn 44 (rs 3), .add 44 73, .sub 44 73, .power 75 504, .turn 48 (rs 3), .add 48 77, .sub 48 77, .power 79 504,
  .root 50 1, .root 54 4, .add 81 82, .turn 83 ks1, .root 58 1, .root 62 4, .add 85 86, .turn 87 ks1, .root 66 1,
  .root 70 4, .add 89 90, .turn 91 ks1, .root 74 1, .root 78 4, .add 93 94, .turn 95 ks1, .root 52 1, .root 56 4,
  .add 97 98, .turn 99 ks1, .root 60 1, .root 64 4, .add 101 102, .turn 103 ks1, .root 68 1, .root 72 4, .add 105 106,
  .turn 107 ks1, .root 76 1, .root 80 4, .add 109 110, .turn 111 ks1]
/-- The line and the element of ℤ[ζ₅] whose fold is strand j. -/
def strand (j : Fin 16) : ℕ × Zeta5 := (84 + 4 * (j.val / 2), if j.val % 2 = 0 then ![-1, -2, 1, -3] else ![1, -3, -1, -2])
def headLines : List Line := [
  .input 0, .dual 0 (.head 0) 128, .input 1, .dual 2 (.head 1) 128, .input 2, .dual 4 (.head 2) 128, .input 3,
  .dual 6 (.head 3) 128, .input 4, .dual 8 (.head 4) 128, .input 5, .dual 10 (.head 5) 128, .input 6,
  .dual 12 (.head 6) 128, .power 9 128, .add 1 14, .sub 1 14, .turn 16 (rs 7), .add 15 17, .power 11 128, .add 3 19,
  .sub 3 19, .turn 21 (rs 7), .add 20 22, .power 13 128, .add 5 24, .sub 5 24, .turn 26 (rs 7), .add 25 27,
  .turn 7 (rs 7), .add 7 29, .power 28 64, .add 18 31, .sub 18 31, .turn 33 (rs 0), .add 32 34, .power 30 64,
  .add 23 36, .sub 23 36, .turn 38 (rs 0), .add 37 39, .power 40 32, .add 35 41, .sub 35 41, .turn 43 (rs 1),
  .add 42 44, .turn 45 (gol 1), .turn 45 (gol 2), .turn 45 (gol 3), .turn 45 (gol 4), .add 45 46, .add 50 47,
  .add 51 48, .add 52 49, .turn 53 (gol 5), .add 53 54, .turn 55 z2, .turn 55 z4, .add 55 56, .add 58 57,
  .turn 59 frob, .add 59 60, .turn 61 (rs 6), .add 61 62, .turn 63 (rs 5), .add 63 64, .turn 65 (rs 4), .add 65 66,
  .turn 67 (rs 3), .add 67 68, .turn 69 ks1]
def hotLines : List Line := [
  .input 0, .dual 0 (.hot 0) 80, .dual 0 (.hot 1) 80, .power 2 32, .add 1 3, .dual 0 (.hot 2) 80, .power 5 64,
  .add 4 6, .dual 0 (.hot 3) 80, .power 8 96, .add 7 9, .dual 0 (.hot 4) 80, .power 11 128, .add 10 12,
  .dual 0 (.hot 5) 80, .power 14 160, .add 13 15, .dual 0 (.hot 6) 80, .power 17 192, .add 16 18]
def productLines : List Line := [.input 0, .dual 0 .all 80]
def gammaLines : List Line := [.input 0, .dual 0 .zero 80]
def lists : List (List Line) := [splitLines, headLines, hotLines, productLines, gammaLines]

/-! ## Numbers -/
def Read.code : Read → List ℕ | all => [0, 0] | zero => [1, 0] | head k => [2, k] | hot k => [3, k]
def Line.code : Line → List ℕ
  | input i => [0, i] | dual x w gain => 1 :: x :: w.code ++ [gain] | turn x n => [2, x, keyCode n] | add x y => [3, x, y]
  | sub x y => [4, x, y] | power x s => [5, x, s] | root x s => [6, x, s]
/-- An integer as twice its size, plus 1 if it is negative. -/
def zig (x : ℤ) : ℕ := 2 * x.natAbs + if x < 0 then 1 else 0
def foldCode (x : ℕ × Zeta5) : List ℕ := 7 :: x.1 :: List.ofFn fun a => zig (x.2 a)
/-- The five lists, each after a line with its place, the first two followed by their folds. -/
def listCode : List (List ℕ) := [8, 0] :: splitLines.map Line.code ++ List.ofFn (foldCode ∘ strand) ++
  [8, 1] :: headLines.map Line.code ++ foldCode (70, -1) :: [8, 2] :: hotLines.map Line.code ++
  [8, 3] :: productLines.map Line.code ++ [8, 4] :: gammaLines.map Line.code
/-- The 240 weights, in groups of four along ζ₅. -/
def weightCode (W : Weights) : List ℕ := (List.finRange 60).flatMap fun t => List.ofFn fun a => zig (W t a)
/-- The bounds smax, ex, etot, s2max, one and prf, and the bounds on errors of dealt and derived keys, as fractions. -/
def bounds : List (ℕ × ℕ) := [(6438, 10), (2255000, 1), (230680000, 1), (9025, 10), (17528, 100), (2665796, 1), (42200, 1),
  (84400, 1)]
/-- The cells that the window refuses at the range g, as the bits of a number. -/
def refused (g : Fin 32) : ℕ := ∑ i : Fin 32, if window (128 * i) g then 0 else 2 ^ i.val
/-- The least value in each range. -/
def starts : List ℕ := (List.range 32).map fun g => (769 * g + 31) / 32 * 769 ^ 3
/-- A test vector in the place of a challenge. It has 171 entries that are not 0, so it is no challenge. -/
def probe : Challenge := fun i => (i.val % 3 : ℕ) - 1
/-- Bounds of one attempt at the edges of the test: on u, the head and the one-hot vector, and the eleven bounds on the
nonce as a first value, a second value and nine times a third. The two rows at the cap on a bound on the nonce both
fail, since the sum of squares binds before this cap. -/
def edges : List (List ℕ) := [
  [0x3969FDF8BCCE533D, 0x3866A09E667F3BCC, 0x3840000000000000, 0x0, 0x0, 0x0],
  [0x3969FDF8BCCE533E, 0x3866A09E667F3BCC, 0x3840000000000000, 0x0, 0x0, 0x0],
  [0x3969FDF8BCCE533D, 0x3866A09E667F3BCD, 0x3840000000000000, 0x0, 0x0, 0x0],
  [0x3969FDF8BCCE533D, 0x3866A09E667F3BCC, 0x3840000000000001, 0x0, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x3850000000000000, 0x3850000000000000, 0x0],
  [0x0, 0x0, 0x0, 0x3850000000000000, 0x3850000000000001, 0x0],
  [0x0, 0x0, 0x0, 0x3850000000000000, 0x3850000000000000, 0x1],
  [0x0, 0x0, 0x0, 0x3850000000000000, 0x384FFFFFFFFFFFE0, 0x1],
  [0x0, 0x0, 0x0, 0x3850000000000000, 0x384FFFFFFFFFFFE1, 0x1], [0x0, 0x0, 0x0, 0x3866A09E667F3BCC, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x3866A09E667F3BCD, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x3855D0D0D0D0D0D0, 0x3810000000000000, 0x3810000000000000],
  [0x8000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0], [0x0, 0x7FF0000000000000, 0x0, 0x0, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x7FF8000000000000], [0x1, 0x1, 0x1, 0x1, 0x1, 0x10000000000000]]
def bitsOf (e : List ℕ) : Proof.Noise.Bits := ⟨e.getD 0 0, e.getD 1 0, e.getD 2 0, fun j => e.getD (3 + min j.val 2) 0⟩
instance (b : Proof.Noise.Bits) : Decidable b.Pass := by unfold Bits.Pass; infer_instance
/-- A number as two limbs of 64 bits and the rest, from the lowest up. -/
def limbs (n : ℕ) : List ℕ := [n % 2 ^ 64, n / 2 ^ 64 % 2 ^ 64, n / 2 ^ 128]
/-- The offset of the mask, the constant that ctL adds, the scale of the row of Γ, the first term of the bound on a key
row, and the numbers above. Each of the last 16 lines holds the verdict of the test and then the bounds. -/
def numberCode : List (List ℕ) := [K0] :: limbs constant :: limbs (roundedQuotient P4) :: [11 * 61440 * 1362236 * 32] ::
  (bounds.flatMap fun x => [x.1, x.2]) :: List.ofFn refused :: starts :: List.ofFn (zig ∘ filled probe) ::
  edges.map fun e => (if (bitsOf e).Pass then 1 else 0) :: e

/-! ## Claims -/
/-- Each line reads earlier lines alone, and pairs that follow the list exist. -/
def Solved : Prop := ∀ l ∈ lists, (∀ i : Fin l.length, ∀ j ∈ l[i].reads, j < i) ∧ ∀ sw ins, ∃ v, Obeys sw ins v 0 l
/-- Pairs that follow the list l give the 16 strands of split. -/
def Splits (l : List Line) : Prop := ∀ sw v ct, Obeys sw (fun _ => ct) v 0 l → ∀ j, split sw ct j = fold (strand j).2 (v (strand j).1)
/-- Pairs that follow the list l give heads on the seven weighted heads. -/
def Joins (l : List Line) : Prop := ∀ sw v (hs : Fin 7 → RingSk × RingSk), Obeys sw (fun i => if h : i < 7 then hs ⟨i, h⟩ else 0) v 0 l →
  heads sw (fun k => scaled (headWeights k) 128 (hs k)) = fold (-1) (v 70)
def Listed : Prop := Splits splitLines ∧ Joins headLines ∧ ∀ sw v,
  (∀ ct, Obeys sw (fun _ => ct) v 0 hotLines → ∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) • scaled (hotWeights k) 80 ct = v 19) ∧
  (∀ ct, Obeys sw (fun _ => ct) v 0 productLines → scaled 1 80 ct = v 1) ∧
  ∀ ct, Obeys sw (fun _ => ct) v 0 gammaLines → scaled rowZero 80 ct = v 1
/-- What the written numbers mean: the bounds, the bound on a key row, the refused cells and the ranges. -/
def Meant : Prop := [smax, ex, etot, s2max, one, prf, (Name.dealt 0).err, (Name.made 0).err] = bounds.map (fun x => (x.1 / x.2 : ℝ)) ∧
  (∀ G ws o i, (Step.sbar i).Runs G ws o →
    o.claim = .known 0 fun σ => (11 * 61440 * 1362236 * 32 : ℕ) + ‖σ Proof.Rows.tp ^ 4‖ * (one * 42200)) ∧
  (∀ k g i, fails k g i = if i.val / 32 = k ∧ (refused g).testBit (i % 32) then 1 else 0) ∧
  ∀ v g, g ≤ rangeOf v ↔ starts.getD g 0 ≤ v
def Digests : Prop := Sums listCode 91984026269281791815135331823275113164 ∧ Sums numberCode 47597599375135226890140718886617729676
/-- The digests of the weights that read the nonces, the heads and the one-hot vectors, and of the factors of the key rows. -/
def Weighed : Prop :=
  Sums ((List.finRange 7).flatMap fun k => List.ofFn fun j => weightCode (xWeights k j)) 73675544908954529170798116575273674526 ∧
  Sums (List.ofFn fun k => weightCode (headWeights k)) 146081115360827612733077998332248364114 ∧
  Sums (List.ofFn fun k => weightCode (hotWeights k)) 64842439100100299815292175817802615637 ∧
  Sums ((List.finRange 5).flatMap fun i => List.ofFn fun j => weightCode fun t => keyRowFactorAt i j t) 112336933956137107896005314147841402486

def Claims : Prop := (Solved ∧ Listed) ∧ (Meant ∧ Digests) ∧ Weighed
end Graupel.Trace.Last
