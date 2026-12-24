import Ogive.Proof.Plan.Fit
import Ogive.Proof.Rows.Sums
/-! # A program that checks the figures of a line on its table

Masses have the unit 2^-280, so that the convolutions are exact. Powers of the ratio of the grid have the unit 2^-64. -/
namespace Ogive.Ints
open Common.Smoothing (force)
open Three (Line)

/-- An upper bound on y^k - 1 in the unit 2^-s, for y at most x / 2^s. -/
def powUp (s x k : ℕ) : ℕ := x ^ k * 2 ^ s / 2 ^ (s * k) + 1 - 2 ^ s
/-- An upper bound on the inverse of the ratio, and on the ratio to the power i - B, less one. -/
def root (g : ℕ) : ℕ := if g = 3 then 20116317054877281742 else 19263451207323153962
def lack (R B i : ℕ) : ℕ := if i < B then powUp 64 R (B - i) else 0
/-- The ends of the intervals, moved outward so that their low bits differ, which the kernel's tables need. -/
def highs (t : Table) : List ℕ := t.masses.map fun x => (x.1 + 2) * 2 ^ (280 - x.2) + x.1
def lows (t : Table) : List ℕ := t.masses.map fun x => x.1 * 2 ^ (280 - x.2) - x.1
/-- The places that p marks have a mass of at most 2^-200, for a list from the place k on in the unit 2^-u. -/
def tailOk (p : ℤ → Bool) (l : List ℕ) (k : ℤ) (u : ℕ) : Bool :=
  dotN (fun j => if p (k + j) then 1 else 0) l 0 0 + 2 ^ (u - 220) ≤ 2 ^ (u - 200)
/-- The weight for one hidden group at the known count i - 2A, in the unit 2^-344, and for three groups, in the unit 2^-904. -/
def wtOne (R A : ℕ) (one : List ℕ) (i : ℕ) : ℕ := 2 ^ 344 + (dotN (lack R (3 * A)) one i 0 + (2 ^ 64 + lack R (2 * A) i) * 2 ^ 60)
def wtThree (R A : ℕ) (three : List ℕ) : ℕ := 2 ^ 904 + (dotN (lack R (3 * A)) three 0 0 + 2 ^ 684)
/-- The window holds the place 0, and the lists bound what they must. -/
def shapeOk (r : Line) (t : Table) (R A : ℕ) (one : List ℕ) : Bool :=
  t.first = -A && A ≤ t.masses.length && t.masses.all (·.2 ≤ 280) && 2 * 2 ^ (64 * 2 ^ r.ρ.g) ≤ R ^ 2 ^ r.ρ.g &&
  0 ≤ r.cut + 2 * A && 0 ≤ r.top && dotN (fun j => 2 ^ 65 + lack R A j) one 0 0 ≤ 3 * 2 ^ 344
def tailsOk (r : Line) (a : ℤ) (two three : List ℕ) : Bool :=
  tailOk (· < r.low) three (a + (a + a)) 840 && tailOk (r.high < ·) three (a + (a + a)) 840 &&
  tailOk (· < r.cut) two (a + a) 560 && tailOk (r.top < ·) two (a + a) 560
def omegaOk (r : Line) (Ω R A : ℕ) (one two three under : List ℕ) : Bool :=
  powUp 344 (wtOne R A one (r.cut + 2 * A).toNat) r.α < 2 ^ 474 &&
  force (r.cut + 2 * A).toNat (fun c =>
    dotN (fun i => if c ≤ i then powUp 344 (wtOne R A one i) r.α else 0) two 0 0 + 2 ^ 814 ≤ Ω * 2 ^ 828) &&
  powUp 904 (wtThree R A three) r.α ≤ Ω * 2 ^ 828 &&
  1000 * 2 ^ r.ρ.g * 2 ^ 770 < r.α * 693 * dotN (fun i => 3 * A - i) under 0 0
def ratesOk (r : Line) (R A : ℕ) (one three : List ℕ) : Bool :=
  8 * wtOne R A one (r.top + 2 * A).toNat * (R ^ r.top.toNat * 768000 ^ 256) ≤
    1000 * 2 ^ 344 * ((2 ^ 64) ^ r.top.toNat * (768000 - 1 * r.ρ.level) ^ 256) &&
  8 * wtThree R A three * 768000 ^ 256 ≤ 1000 * 2 ^ 904 * (768000 - 3 * r.ρ.level) ^ 256
def check (r : Line) (t : Table) : Bool :=
  force (root r.ρ.g) fun R => force t.first.natAbs fun A => forceL (highs t) fun one => forceL (lows t) fun low =>
  forceL (convL one one) fun two => forceL (convL two one) fun three => forceL (convL (convL low low) low) fun under =>
  shapeOk r t R A one && tailsOk r t.first two three && omegaOk r t.omega R A one two three under && ratesOk r R A one three
theorem checked : lines.all (fun x => check x.1 x.2) = true := by decide +kernel
end Ogive.Ints
