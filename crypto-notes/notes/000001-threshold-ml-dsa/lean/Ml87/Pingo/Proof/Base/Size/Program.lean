import Ml87.Pingo.Statement.Base.Scores
-- A copy of `Pingo.Bound.Proof.Size.Program`, cut to what is used here.
/-! # Computable bounds on the masses of rounded normals, cosines and sums of scores -/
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

end Pingo.Bound.Size
