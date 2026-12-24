import Pingo.Coin.Statement.Rows
import Ml87.Pingo.Proof.Base.Size.Program
import Ml87.Pingo.Statement.Base.Scores
/-! # The program that bounds the mean mass of the lack, for small deviations -/
namespace Pingo.Room.Size
open Pingo.Coin (Row)
open Pingo.Scores (start)
open Pingo.Bound.Size

/-- The least value that is kept for an honest score with the mean `M/2³⁰`. -/
def least (b : ℕ) (M : ℤ) : ℤ := M / 2 ^ 30 - (6 * b / 2 ^ 14 : ℕ)

/-- The masses of an honest score from `least` on. -/
def honest (b : ℕ) (M : ℤ) (j : ℕ) : ℕ := force ((least b M + j) * 2 ^ 30 - M).natAbs fun z =>
  if z ≤ 4 * b ^ 2 then normal b z else normal b (z - 2 ^ 30)

def honestPack (b K : ℕ) (M : ℤ) (next : ℕ → ℕ → Bool) : Bool :=
  decide (M ≤ 10 * 2 ^ 30 ∧ least b M ≤ 0) &&
    feed (honest b M) 132 (21 * b / 2 ^ 14 + 1) (spread K (21 * b / 2 ^ 14 + 1) next) (2 ^ 108) (2 ^ 108)

/-- The sum of `w (x + i)` over `i < n`. -/
def sumTo (w : ℕ → ℕ) (x n : ℕ) : ℕ := Nat.rec 0 (fun i s => s.add (w (x.add i))) n

/-- Adds the parts of the shells `l < n`, with each cell in `m` parts. -/
def shells (b A m n : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec next (fun l go x s => force (1025 * b * fine l) fun E => force (start l - start (l + 1)) fun c =>
    cells (m * E) ((2 ^ 20 - A) * 2 ^ 23) ((2 ^ 20 - A) * 2 ^ 24) ((2 ^ 20 - A) * 2 ^ 23) c fun w₀ =>
    cells (m * E) (m * ((2 ^ 20 - A) * 2 ^ 24) + 2 ^ 43) (2 ^ 44) (2 ^ 43) c fun w =>
      feed (fun j => Nat.rec (sumTo w₀ 0 m) (fun i _ => sumTo w (i.mul m) m) j) 132 (2 * E / (3 * 2 ^ 44)) go x s) n

def cheaterPack (b K A m : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  shells b A m 16 (spread K (top b A + 1) next) (2 ^ 127 + 2 ^ 33 * 2 ^ (132 * top b A)) (2 ^ 127 + 2 ^ 33)

def tests (r : Row) (z K : ℕ) (A : ℤ) (W W' U U' V V' Y Y' : ℕ) : Bool :=
  (List.range (min r.f (r.active - 1) + 1)).all fun k =>
    force (r.v0 - (r.active - k : ℕ) * least r.Bt (meanPlus r.Bt) - k * (offPlus r.Bt / 2 ^ 20)).toNat fun i =>
    force (256 * r.nE - r.v1 - (r.active - k : ℕ) * least r.Bt (meanMinus r.Bt) - k * (A / 2 ^ 20)).toNat fun i' =>
      decide ((beyond K W W' U U' (r.active - k) k i + beyond K V V' Y Y' (r.active - k) k i' / 2 ^ r.nE + 1 +
        2 ^ (128 * r.active) / 2 ^ 99) * 2 ^ 72 * 10 ^ 5 ≤ z * 2 ^ (128 * r.active))

/-- The row has `2⁷² E[δ⁺ + δ⁻] ≤ z/10⁵` for each number of cheaters. -/
def check (r : Row) (z : ℕ) (A : ℤ) (m : ℕ) : Bool :=
  decide (108200 ≤ r.Bt ∧ r.Bt ≤ 45 * 2 ^ 14 ∧ 15 * 2 ^ 14 ≤ m * r.Bt ∧ 1 ≤ r.active ∧ r.active ≤ 17 ∧ offMinus r.Bt ≤ A ∧
    offPlus r.Bt ≤ A ∧ A < 16 * 2 ^ 20 ∧ 128 ≤ r.v0 ∧ r.v1 + 128 ≤ 256 * r.nE ∧ r.f ≤ 8) &&
  force (129 * r.active + 1) fun K => force (offPlus r.Bt % 2 ^ 20).toNat fun a => force (A % 2 ^ 20).toNat fun a' =>
  honestPack r.Bt K (meanPlus r.Bt) fun W W' => honestPack r.Bt K (meanMinus r.Bt) fun V V' =>
  cheaterPack r.Bt K a m fun U U' =>
    if a' = a then tests r z K A W W' U U' V V' U U' else cheaterPack r.Bt K a' m (tests r z K A W W' U U' V V')

end Pingo.Room.Size
