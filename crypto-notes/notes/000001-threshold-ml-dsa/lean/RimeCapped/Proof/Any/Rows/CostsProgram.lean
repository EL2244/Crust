import RimeCapped.Proof.Any.Rows.Plan
import RimeCapped.Proof.Rows.CostsProgram
/-! # The program that bounds Λ/a for each number of honest signers -/
namespace RimeCapped.Any.Rows
open RimeCapped.Num
open RimeCapped.Rows (Setting enUp placeDown)

/-- Computes bounds on the exponentials of R Γ_flag and of R (Γ_rel - Γ₀)⁺ at the squared length v, tests the side conditions, and passes the bounds on. -/
def pair (s : Setting) (v : ℚ) (k : ℚ → ℚ → Bool) : Bool :=
  fix (s.clip v) fun c => fix (up (s.a * (1 / 2 ^ 200 + enUp * c))) fun y => fix (s.flag y) fun f => fix (s.bend v) fun b =>
  fix (s.release c b) fun h =>
  decide (0 < v ∧ v ≤ 1 / 2 ∧ 0 < placeDown v s.l ∧ c ≤ 1 / 2 ∧ 0 ≤ b ∧ s.flagPower y < 2 ^ 64 ∧ f < 2 ^ 64 ∧ h < 2 ^ 64) &&
    fix (expUp f) fun F => fix (expUp h) fun H => k F H
/-- Collects these bounds at the squared lengths v z, for z below n. -/
def collect (s : Setting) (v : ℕ → ℚ) (k : (ℕ → ℚ × ℚ) → Bool) : ℕ → (ℕ → ℚ × ℚ) → Bool
  | 0, g => k g
  | z + 1, g => fix (v z) fun x => pair s x fun F H => collect s v k z fun i => if i = z then (F, H) else g i
/-- A bound on ψ_h from the two bounds and a lower bound on M. -/
def psiUp (lo : ℚ) (h : ℕ) (x : ℚ × ℚ) : ℚ := fix (up (x.1 ^ h)) fun F => fix (up (x.2 ^ h)) fun H => up (F - 1 + F * (H - 1) / lo ^ h)
/-- Adds f z for z below n. -/
def total (f : ℕ → ℚ) (k : ℚ → Bool) : ℕ → ℚ → Bool
  | 0, acc => k acc
  | z + 1, acc => fix (up (acc + f z)) (total f k z)

/-- An upper bound on the square of level z. -/
def squareUp (r : Ints) (z : ℕ) : ℚ :=
  if z < r.counts.length then (sqrtUp ((r.lv + z * r.dl) / 2 ^ 24) + sqrtUp r.rounding) ^ 2
  else r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24
def rateAt (r : Ints) (z : ℕ) : ℚ := r.picked.rates.getD z 0
/-- The weight of ψ_h at level z after summation by parts. -/
def weightAt (r : Ints) : ℕ → ℚ
  | 0 => 1 - rateAt r 0
  | z + 1 => rateAt r z - rateAt r (z + 1)
/-- The number g of holders, and what the printed factor leaves for the bracket of Λ. -/
def held (r : Ints) : ℕ := r.shape.N - r.T + 1
def room (r : Ints) : ℚ := down (((r.shown.factor * lnTwoDown - side r - 1 / 2 ^ 100) * r.picked.a / held r - r.Q * r.picked.Γ0) /
  ((1 + 1 / 2 ^ 74) * r.Qa * 4))
/-- The check of a row. -/
def costsOk (r : Ints) : Bool :=
  fix (r.lm / 2 ^ 16) fun l => fix (up (expUp l)) fun hi => fix (down (expDown l)) fun lo => fix (room r) fun B =>
  decide ((0 ≤ l ∧ l ≤ 1 ∧ 1 < lo) ∧ (0 < r.picked.a ∧ r.picked.a ≤ 2 ^ 60 ∧ 0 < r.picked.R ∧ held r * r.Qa ≤ 2 ^ 100) ∧
    (rateAt r 40 = 0 ∧ r.counts.length ≤ 40 ∧ ∀ z < 41, 0 ≤ weightAt r z ∧ squareUp r z ≤ squareUp r 40) ∧ 0 ≤ r.shown.factor ∧ 0 ≤ B ∧
    held r * (r.Q * r.picked.Γ0 + (1 + 1 / 2 ^ 74) * r.Qa * 4 * B) / r.picked.a + 1 / 2 ^ 100 ≤ r.shown.factor * lnTwoDown - side r) &&
  collect ⟨l, lo, hi, r.picked.a, r.picked.R, r.picked.Γ0⟩ (squareUp r) (fun g => (List.range (min r.T (held r))).all fun h =>
    total (fun z => weightAt r z * psiUp lo (h + 1) (g z)) (fun S => decide (S ≤ B * ((h + 1 : ℕ) * r.picked.R))) 41 0) 41 fun _ => (0, 0)
end RimeCapped.Any.Rows
