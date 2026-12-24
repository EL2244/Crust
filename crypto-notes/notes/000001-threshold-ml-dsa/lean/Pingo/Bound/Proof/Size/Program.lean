import Pingo.Scores.Statement.Shells
import Pingo.Coin.Statement.Rows
/-! # The program that bounds the mean mass of the lack

Masses are integers at the scale `2¹²⁸`, rounded up. A list of masses is packed into one integer, so that a convolution is a
product of integers. The inner loops name the operations on `ℕ` directly, which the kernel runs faster. -/
namespace Pingo.Bound.Size
open Pingo.Coin (Row)
open Pingo.Scores (start)

/-- Evaluates `n` before it is passed on. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f m.succ) n

/-- Appends the values `w j` for `j < n` to `a` as digits in the base `B`, from the top down, and adds them to `s`. -/
def append (w : ℕ → ℕ) (B n x : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (fun a s => force (x.add a) fun x => force s (next x))
    (fun j go a s => force (w j) fun c => force (((a.mul B.succ).add c).sub a) fun a => go a (s.add c)) n
/-- Adds the values `w j` for `j < n` to `x` as digits in the base `2^K`, and to `s`. -/
def feed (w : ℕ → ℕ) (K n : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  fun x s => force (Nat.pow 2 K) fun B => append w B n x next 0 s

/-- The ends of the shells at 20 bits, rounded up. -/
def fine (l : ℕ) : ℕ := [16290660, 16788147, 17024904, 17290602, 17542335, 17774485, 18045477, 18282365, 18548019, 18797204,
  19134202, 19577113, 20090095, 20753333, 21600296, 25184491].getD l 0

/-- A bound on `e^{-n/d}` at the scale `2¹⁹²`, from `(1 - y + y²/2)^{2¹⁶}` at `y = n/(2¹⁶ d)`. -/
def expNeg (n d : ℕ) : ℕ := force (d * 2 ^ 16) fun D =>
  Nat.rec ((2 * D ^ 2 + n ^ 2 - 2 * n * D) * 2 ^ 192 / (2 * D ^ 2) + 1) (fun _ t => ((t.pow 2).shiftRight 192).succ) 16

/-- A bound on the mass of a rounded normal value of deviation `b/2¹⁴` at the distance `z/2³⁰` from its mean. -/
def normal (b z : ℕ) : ℕ :=
  force (z ^ 2) (expNeg · (2 ^ 33 * b ^ 2)) * 2 ^ 14 * 398942281 *
    (73728 * b ^ 8 + 384 * z ^ 2 * b ^ 4 + z ^ 4 + 2 ^ 66 * b ^ 4 - 12288 * 2 ^ 27 * b ^ 6) * 2 ^ 128 /
    (10 ^ 9 * 73728 * b ^ 9 * 2 ^ 192) + 1

/-- The least value that is kept for an honest score with the mean `M/2³⁰`. -/
def least (b : ℕ) (M : ℤ) : ℤ := M / 2 ^ 30 - 6 * (b / 2 ^ 14 : ℕ)

/-- The masses of an honest score from `least` on. -/
def honest (b : ℕ) (M : ℤ) (j : ℕ) : ℕ := force ((least b M + j) * 2 ^ 30 - M).natAbs (normal b)

/-- Bounds on `c/2³²` times the mass of the cosine within `R/E` of `(X + j S)/E`, passed on as a function of `j`. -/
def cells {α : Type} (E X S R c : ℕ) (next : (ℕ → ℕ) → α) : α :=
  force (E ^ 2) fun E₂ => force (112 * (254 * R) ^ 2) fun u₂ => force (7 * (254 * R) ^ 4) fun u₄ =>
  force (224 * (127 * R ^ 2) + 1) fun v₁ => force (96 * (127 * R ^ 2) ^ 2) fun v₂ =>
  force (6376846072 * c * 2 * R * 2 ^ 96 * 1048576 + 1) fun p => force (E.gcd (X.gcd S)) fun g =>
  force (1048576 * (10 ^ 9 * 672 * E ^ 9 * (E / g) ^ 246)) fun q => force (g ^ 2) fun g₂ => force X fun X => force S fun S =>
    next fun j => force ((X.add (j.mul S)).pow 2) fun Y => force (E₂.sub Y) fun D =>
      force ((((D.pow 2).mul ((((((D.pow 2).mul 672).add (u₂.mul Y)).add v₂).add D).sub (v₁.mul D))).add (u₄.mul (Y.pow 2))).mul
        ((D.div g₂).pow 123)) fun B => ((((p.mul B).add (j.mod 1048576)).sub B).div q).succ

/-- The largest value of a cheater's score over its least one. -/
def top (b A : ℕ) : ℕ := (A * 2 ^ 24 + 1025 * b * fine 15) / 2 ^ 44

/-- Adds the parts of the shells `l < n` in the masses of a cheater's score `⌊A/2²⁰ + b_l ω₊⌋`, for `A < 2²⁰`. -/
def shells (b A n : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec next (fun l go x s => force (1025 * b * fine l) fun E => force (start l - start (l + 1)) fun c =>
    cells E ((2 ^ 20 - A) * 2 ^ 23) 0 ((2 ^ 20 - A) * 2 ^ 23) c fun w₀ =>
    cells E ((3 * 2 ^ 19 - A) * 2 ^ 24) (2 ^ 44) (2 ^ 43) c fun w =>
      feed (fun j => Nat.rec (w₀ 0) (fun i _ => w i) j) 132 (2 * E / (3 * 2 ^ 44)) go x s) n

/-- `2⁵² e^δ`, rounded up and down. -/
def stepUp : ℕ := 4515810124676287
def stepDown : ℕ := 4515810124676286

/-- Digit `j` of `x` in the base `2¹³²`. -/
def digit (x j : ℕ) : ℕ := (x.shiftRight (j.mul 132)).mod (2 ^ 132)

/-- From `n` masses in the base `2¹³²` and their sum to the base `2^K`, as they are and times `e^{δ j}`. -/
def spread (K n : ℕ) (next : ℕ → ℕ → Bool) (x s : ℕ) : Bool :=
  decide (s < 2 ^ 129 ∧ x < 2 ^ (132 * n)) && feed (digit x) K n (fun W _ =>
    feed (fun j => (((digit x j).mul (stepUp.pow j)).shiftRight (j.mul 52)).succ) K n
      (fun W' s' => decide (s' < 2 ^ 129) && next W W') 0 0) 0 0

/-- The masses of an honest score. The first holds all lower values. -/
def honestPack (b K : ℕ) (M : ℤ) (next : ℕ → ℕ → Bool) : Bool :=
  decide (M ≤ 10 * 2 ^ 30 ∧ least b M ≤ 0) &&
    feed (honest b M) 132 (21 * (b / 2 ^ 14) + 1) (spread K (21 * (b / 2 ^ 14) + 1) next) (2 ^ 108) (2 ^ 108)

/-- The masses of a cheater's score. The first holds the negative cosines, and the last the largest ones. -/
def cheaterPack (b K A : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  shells b A 16 (spread K (top b A + 1) next) (2 ^ 127 + 2 ^ 30 * 2 ^ (132 * top b A)) (2 ^ 127 + 2 ^ 30)

/-- The sum of the digits of `x` from place `i` on. -/
def above (x K i : ℕ) : ℕ := (x >>> (K * i)) % (2 ^ K - 1)

/-- A bound on `E (e^{δ (x - x₀)} - 1)₊` for the sum `x` of `h` honest scores and `k` scores of cheaters, where `x₀` lies `i` above the
least value. -/
def beyond (K W W' U U' h k i : ℕ) : ℕ :=
  above (W' ^ h * U' ^ k) K i * 2 ^ (52 * i) / stepDown ^ i + 1 - above (W ^ h * U ^ k) K i

/-- The means and offsets of the scores, rounded up: `M/2³⁰` for honest scores and `A/2²⁰` for cheaters, on each side. -/
def meanPlus (b : ℕ) : ℤ := 2 ^ 20 - (b ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 7) : ℕ)
def meanMinus (b : ℕ) : ℤ := 2 ^ 20 + 2 ^ 22 + 1 + (b ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 7) + 1 : ℕ)
def offPlus (b : ℕ) : ℤ := 2 ^ 20 + (236 * b * 2 ^ 6 / 10 ^ 4 + 1 : ℕ) + 3873 - (b ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 17) : ℕ)
def offMinus (b : ℕ) : ℤ := 2 ^ 20 + (236 * b * 2 ^ 6 / 10 ^ 4 + 1 : ℕ) + 3873 + (b ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 17) + 1 : ℕ)

/-- The test for each number `k` of cheaters, where `A/2²⁰` serves as the offset on the lower side. -/
def tests (r : Row) (z K : ℕ) (A : ℤ) (W W' U U' V V' Y Y' : ℕ) : Bool :=
  (List.range (min r.f (r.active - 1) + 1)).all fun k =>
    force (r.v0 - (r.active - k : ℕ) * least r.Bt (meanPlus r.Bt) - k * (offPlus r.Bt / 2 ^ 20)).toNat fun i =>
    force (256 * r.nE - r.v1 - (r.active - k : ℕ) * least r.Bt (meanMinus r.Bt) - k * (A / 2 ^ 20)).toNat fun i' =>
      decide ((beyond K W W' U U' (r.active - k) k i + beyond K V V' Y Y' (r.active - k) k i' / 2 ^ r.nE + 1 +
        2 ^ (128 * r.active) / 2 ^ 99) * 2 ^ 72 * 10 ^ 5 ≤ z * 2 ^ (128 * r.active))

/-- The row has `2⁷² E[δ⁺ + δ⁻] ≤ z/10⁵` for each number of cheaters. The offset `A` on the lower side is any value of at least
`offMinus`. If it agrees with `offPlus` modulo `2²⁰`, one list of masses serves both sides. -/
def check (r : Row) (z : ℕ) (A : ℤ) : Bool :=
  decide (15 * 2 ^ 14 ≤ r.Bt ∧ r.Bt ≤ 45 * 2 ^ 14 ∧ 1 ≤ r.active ∧ r.active ≤ 17 ∧ offMinus r.Bt ≤ A ∧ offPlus r.Bt ≤ A ∧ A < 32 * 2 ^ 20 ∧
    256 ≤ r.v0 ∧ r.v1 + 256 ≤ 256 * r.nE ∧ r.f ≤ 8) &&
  force (129 * r.active + 1) fun K => force (offPlus r.Bt % 2 ^ 20).toNat fun a => force (A % 2 ^ 20).toNat fun a' =>
  honestPack r.Bt K (meanPlus r.Bt) fun W W' => honestPack r.Bt K (meanMinus r.Bt) fun V V' =>
  cheaterPack r.Bt K a fun U U' =>
    if a' = a then tests r z K A W W' U U' V V' U U' else cheaterPack r.Bt K a' (tests r z K A W W' U U' V V')

end Pingo.Bound.Size
