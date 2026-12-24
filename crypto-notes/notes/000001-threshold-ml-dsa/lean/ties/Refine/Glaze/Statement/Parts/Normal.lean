import Refine.Glaze.Statement.Parts.Ranges
/-! # The samplers of normal.rs, as integer programs (section 6 of specs/glaze.md)

The programs read the tables of tables.rs. Parts/Tables says how near a value lies to the inverse of its distribution
function. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

namespace Normal
/-- The Chebyshev series with the coefficients c at t, by Clenshaw's rule, with 112 bits after the point. Each product is
rounded down. -/
def chebyshev (c : List ℤ) (t : ℤ) : ℤ :=
  let b := c.tail.foldr (fun x (b : ℤ × ℤ) => (x + 2 * t * b.1 / 2 ^ 112 - b.2, b.1)) (0, 0)
  c.headD 0 + t * b.1 / 2 ^ 112 - b.2
/-- For a chance p / 2^192, let l be -log2 of it: the count k of leading zero bits, plus the series of the rest. The piece i
has 2^i ≤ k < 2^(i + 1), or is 0 at k = 0, and the place of l in the piece is 2^(1 - i) l - 3. -/
def locate (p : ℕ) : ℕ × ℤ :=
  let k := 191 - Nat.log 2 p
  let l := k * 2 ^ 112 + chebyshev (ints tables.LOG2.val) ((p * 2 ^ k / 2 ^ 78 : ℕ) - 3 * 2 ^ 112)
  let i := Nat.log 2 k
  (i, 2 * l / 2 ^ i - 3 * 2 ^ 112)
/-- The series of a table of seven pieces, at the chance p / 2^192. -/
def invert (rows : Std.Array (Std.Array I128 32#usize) 7#usize) (p : ℕ) : ℤ :=
  chebyshev (ints (rows.val[(locate p).1]!).val) (locate p).2

/-- A standard normal value with 80 bits after the point, from 24 bytes: a sign bit over 191 bits x, drawn again while
x < 2^96, and the size at the chance (x + 1) / 2^192. -/
def standard : Flow → ℕ → Option (ℤ × ℕ) := firstKept 24 fun b =>
  let x := number b % 2 ^ 191
  let z := roundedUp (invert tables.NORMAL (x + 1)) 32
  if x < 2 ^ 96 then none else some (if number b < 2 ^ 191 then z else -z)

/-- Sixteen bytes as two words, the high one first. -/
def wide (b : Bytes) : ℕ := number (b.take 8) * 2 ^ 64 + number ((b.drop 8).take 8)
/-- The level of the lower end of shell s, with 192 bits after the point: 2^-78, s / 32, 31 / 32 + (s - 31) / 1024 and
1 - 2^-78. -/
def level (s : ℕ) : ℕ :=
  if s = 0 then 2 ^ 114 else if s ≤ 31 then s * 2 ^ 187 else if s < 63 then 31 * 2 ^ 187 + (s - 31) * 2 ^ 182 else 2 ^ 192 - 2 ^ 114
/-- The radius in shell s, with 64 bits after the point. It reads 16 bytes as u, and inverts the lesser tail of the level
p_s + u (p_(s+1) - p_s), rounded up. -/
def radius (s : ℕ) (f : Flow) (i : ℕ) : ℤ :=
  let p := level s + (wide (read f i 16) * (level (s + 1) - level s) + (2 ^ 128 - 1)) / 2 ^ 128
  roundedUp (if s < 16 then invert tables.RADIUS_LOW p else invert tables.RADIUS_HIGH (2 ^ 192 - p)) 48

/-- The masses of the values from -224 to j - 224, summed. -/
def mass (j : ℕ) : ℕ := ∑ y ∈ Finset.range (j + 1), (nats tables.ROUND.val)[((y : ℤ) - 224).natAbs]!
/-- A value of the discrete Gaussian of deviation 16 around the centre c, which has 64 bits after the point. A try reads 24
bytes. The first 16 name a value y of the table, or its leftover, and the last 8 keep y with the chance of the series KEEP at
(2 y r - r^2) / 256, for r = c less the nearest integer. -/
def round (c : ℤ) : Flow → ℕ → Option (ℤ × ℕ) := firstKept 24 fun b =>
  let r := c - roundedUp c 64 * 2 ^ 64
  let place := (List.range 449).countP (mass · ≤ wide b)
  let y : ℤ := place - 224
  let keep := chebyshev (ints tables.KEEP.val) ((2 * y * r - rounded (r * r) 64) * 2 ^ 40) / 2 ^ 48
  if place < 449 ∧ (number (b.drop 16) : ℤ) < keep then some (roundedUp c 64 + y) else none
/-- The rounder holds the partial sums of its table. -/
def IsRounder (r : normal.Rounder) : Prop := nats r.sums.val = (List.range 449).map mass
end Normal

/-- **The samplers compute these programs** on each stream, and never panic. A normal value is below 16 in size, a radius
lies in [0, 32), and a rounded value lies within 224 of the integer nearest to its centre. -/
def Normals : Prop :=
  normal.Rounder.new ⦃ r => Normal.IsRounder r ⦄ ∧ ∀ d f i, Gives d f i →
    Runs (normal.standard d) (Normal.standard f i) (fun r y => r.1.val = y.1 ∧ |y.1| < 16 * 2 ^ 80 ∧ Gives r.2 f y.2) ∧
    (∀ n : Usize, Runs (normal.vector_wide d n) (draws (Normal.standard f) n.val i) fun r y => ints r.1.val = y.1 ∧ Gives r.2 f y.2) ∧
    (∀ s : Usize, s.val < 63 → normal.radius d s ⦃ r d' => r.val = Normal.radius s.val f i ∧ 0 ≤ r.val ∧ r.val < 32 * 2 ^ 64 ∧
      Gives d' f (i + 16) ⦄) ∧
    ∀ r (c : I128), Normal.IsRounder r → |c.val| < 2 ^ 120 → Runs (normal.Rounder.round r d c) (Normal.round c.val f i)
      fun r y => r.1.val = y.1 ∧ |y.1 - roundedUp c.val 64| ≤ 224 ∧ Gives r.2 f y.2

end Refine.Glaze
