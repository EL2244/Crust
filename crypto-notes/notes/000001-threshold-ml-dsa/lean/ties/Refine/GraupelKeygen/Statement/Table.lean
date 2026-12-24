import Refine.MoulinUnaided.Statement.Tools
import Graupel.Statement.Table
import Graupel.Statement.Sampler
import Graupel.Keygen.Checks.Statement
import Rust.GraupelKeygen.Types
/-! # The long row, the rows of the table, the claims, and what an uploader draws

Sections 2 to 6 and Tables 3 and 5 of specs/graupel-keygen.md. The primes of the rows are those of the model's table,
and the primes and counts of the claims are those of Graupel.Keygen.Checks. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Common Refine.MoulinUnaided.Wire
open _root_.Graupel (chainPrimes lockPrimes allRows tableScan tableEntry chainWeight)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)

/-- The first n values of f. -/
def upTo {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

/-! ## The long row
It carries sk from place 0, then its square, ok, the lock secrets g, their products with ok, s, a and two bits. Then come
the bare masks: m, m2, m3, the masks n of the digit sums, and Γ. -/
namespace At
abbrev sk2 : ℕ := 61440
abbrev ok : ℕ := 122880
abbrev g : ℕ := 138240
abbrev gok : ℕ := 143040
abbrev s : ℕ := 219840
abbrev a : ℕ := 222656
abbrev bits : ℕ := 222784
abbrev m : ℕ := 222786
abbrev m2 : ℕ := 251458
abbrev m3 : ℕ := 251970
abbrev n : ℕ := 252482
abbrev gamma : ℕ := 256846
abbrev long : ℕ := 256974
end At

/-! ## The rows of the table -/
abbrev Kind := graupel_keygen.graupel_fhe.table.RowKind
/-- The name under which the halves c₁ of a kind of row are drawn. -/
def label : Kind → String
  | .SigningKey => "signing-key" | .Zero => "zero" | .Lock => "lock" | .Relinearize => "relinearize" | .ToOpening => "to-opening"
  | .Rotate16 => "rotate-16" | .Frobenius => "frobenius" | .InvertZeta5 => "invert-zeta5" | .RotateSource => "rotate-source"
  | .Zeta11Source => "zeta11-source" | .InvertSource => "invert-source" | .Seed => "seed" | .ConjugateKey => "conjugate-key"
  | .Gamma => "gamma"
/-- A row: its kind, its number among the rows of this kind, its primes, and its values at each prime. -/
structure Shape where (kind : Kind) (number : ℕ) (primes : List ℕ) (count : ℕ)
def numbered (l : List (Kind × ℕ)) : List (Kind × ℕ) := l.flatMap fun x => upTo x.2 (x.1, ·)
/-- The 72 rows in the order of the table's file. -/
def shapes : List Shape :=
  (numbered [(.SigningKey, 1), (.Zero, 3)]).map (fun x => ⟨x.1, x.2, chainPrimes.take 6, 15360⟩) ++
  (numbered [(.Lock, 20)]).map (fun x => ⟨x.1, x.2, lockPrimes, 15360⟩) ++
  List.zipWith (fun x r => ⟨x.1, x.2, r.primes, 61440⟩) (numbered [(.Relinearize, 6), (.ToOpening, 6), (.Rotate16, 6),
    (.Frobenius, 6), (.InvertZeta5, 3), (.RotateSource, 7), (.Zeta11Source, 2), (.InvertSource, 3), (.Seed, 3),
    (.ConjugateKey, 5), (.Gamma, 1)]) allRows
def shape (r : ℕ) : Shape := shapes.getD r ⟨.Zero, 0, [], 0⟩
/-- The errors of all rows lie in a row, in the table's order but for the three seed rows, which come last. This is the
place of the first error of row r. Each 61,440 places are one group. -/
def offset (r : ℕ) : ℕ := if (shape r).kind = .Seed then 61440 * (51 + (shape r).number) else
  ∑ i ∈ range r with (shape i).kind ≠ .Seed, (shape i).count
/-- The primes of group b are those of its rows. The tie, group 54, holds the first three. -/
def holds (b : Fin 55) : Finset (Fin 34) :=
  {l | if b = 54 then l.val < 3 else ∃ r < 72, offset r / 61440 = b ∧ prime l ∈ (shape r).primes}
/-- The bits of an uploader's projection, and the square of the bound on a group's error at 128 uploaders. -/
def width (b : ℕ) : ℕ := if b < 51 then 16 else if b < 54 then 22 else 38
def boundSq (b : ℕ) : ℕ := if b < 51 then 42193 ^ 2 else if b < 54 then 2665511 ^ 2 else 2 ^ 75

/-! ## The claims -/
/-- A claim on the rows at prime l, on t, or on the shares at prime l of Q. -/
inductive Target | rows (l : Fin 34) | key | shares (l : Fin 6)
abbrev Target.p : Target → ℕ | rows l => prime l | key => q | shares l => primeQ l
def Target.digits (k : Target) : ℕ := Nat.clog 3 k.p
/-- The 248 claims in order. -/
def targets : List Target := (List.finRange 34).flatMap (fun l => List.replicate (count l) (.rows l)) ++
  List.replicate 6 .key ++ (List.finRange 6).flatMap fun l => List.replicate 10 (.shares l)
def target (c : ℕ) : Target := targets.getD c .key
/-- The number of the first digit sum of claim c, and the claim and digit of digit sum d. -/
def firstDigit (c : ℕ) : ℕ := ∑ i ∈ range c, (target i).digits
def ofDigit (d : ℕ) : ℕ × ℕ := ((List.range 248).flatMap fun c => upTo (target c).digits (c, ·)).getD d (0, 0)

/-! ## Draws -/
/-- A stream for each line of Table 3 of specs/graupel-keygen.md and each number. -/
abbrev Lines := ℕ → ℕ → Stream
def lines (O : Calls) (key : Bytes) : Lines := fun l n => O.prf key (purpose "draw") [ascii "u" ++ le 1 l, le 2 n]
/-- Value n of Chain(i; named): draws of the signing sampler under the first i weights of its chain and then those named. -/
def chain (i : ℕ) (named : List ℕ) (f : Stream) (n : ℕ) : ℤ :=
  let w := (List.range' 1 i).map chainWeight ++ named
  ∑ k : Fin w.length, w[k] * tableScan fun b => f (16 * (w.length * n + k) + b)
/-- Draw n from the table of variance 25.92 cut at 60. -/
def rowDraw (f : Stream) (n : ℕ) : ℤ :=
  let x := ∑ b : Fin 16, (f (16 * n + b)).val * 256 ^ b.val
  let size : ℤ := #{k ∈ Icc 1 60 | x / 2 < tableEntry (√25.92) 60 16 k}
  if x % 2 = 1 then -size else size
/-- W, and the nearest integer to W / 2^24. -/
def weight (k : ℕ) : ℤ := if k = 0 then 3478207438 else 141967651
def rounded (k : ℕ) : ℤ := if k = 0 then 207 else 8
/-- The tie's vector 2^24 γ - W a. -/
def tie (γ a : ℕ → ℤ) (k : Fin 128) : ℤ := 2 ^ 24 * γ k - weight k * a k

variable (f : Lines)
def secretMask (k : ℕ) : ℤ := chain 12 [5018819977] (f 1 0) k
def gammaNoise (k : ℕ) : ℤ := chain 19 [650 * 2 ^ 43] (f 2 0) k
/-- The masks m: 512 for each group, and then the low and the high limb of the tie's. -/
def projectionMask (n : ℕ) : ℤ :=
  let b := n / 512
  if b < 51 then chain 3 [60, 6] (f 3 b) (n % 512) else if b < 54 then chain 5 [4218] (f 3 b) (n % 512)
  else if b = 54 then chain 6 [6962] (f 4 0) (n % 512) else chain 5 [6747] (f 4 1) (n % 512)
def secondMask (r : ℕ) : ℤ := chain 9 [5764803] (f 5 0) r
def thirdMask (r : ℕ) : ℤ := chain 10 [49407927] (f 5 1) r
def drawnDigit (c j : ℕ) : ℤ := chain 12 [5018819977] (f 6 c) j
/-- Round 23, step 1: the uploader's part of Γ. -/
def gammaShare (k : ℕ) : ℤ := (2 ^ 30 * weight k * secretMask f (At.a + k) + gammaNoise f k + 2 ^ 53) / 2 ^ 54
/-- Round 23, step 2: on rows and on t the masks of a claim move so that they join to 0 modulo its prime. -/
def digitMask (c j : ℕ) : ℤ := drawnDigit f c j - if 188 ≤ c then 0 else
  digit ((∑ i ∈ range (target c).digits, 3 ^ i * drawnDigit f c i : ℤ) : ZMod (target c).p).valMinAbs j
/-- The integer that the uploader takes from place k of the long row. -/
def own (k : ℕ) : ℤ :=
  if k < At.bits then secretMask f k else if k < At.m then 0 else if k < At.m2 then projectionMask f (k - At.m)
  else if k < At.m3 then secondMask f (k - At.m2) else if k < At.n then thirdMask f (k - At.m3)
  else if k < At.gamma then digitMask f (ofDigit (k - At.n)).1 (ofDigit (k - At.n)).2 else gammaShare f (k - At.gamma)
/-- The values that it deals: its mask on ok, and the joined masks of each claim on shares. -/
def dealt (k : ℕ) : ℤ := if k < 15360 then secretMask f (At.ok + k) else
  ∑ j ∈ range 18, 3 ^ j * digitMask f (188 + (k - 15360)) j
/-- The error of row r, and all errors in a row. -/
def rowError (r k : ℕ) : ℤ := if (shape r).kind = .Seed then chain 2 [22, 8] (f 8 r) k else rowDraw (f 7 r) k
def error (n : ℕ) : ℤ := ∑ r ∈ range 72 with offset r ≤ n ∧ n < offset r + (shape r).count, rowError f r (n - offset r)
end Refine.GraupelKeygen
