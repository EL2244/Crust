import RimeCapped.Proof.Rows.Plan
/-! # The program that bounds Λ/a -/
namespace RimeCapped.Rows
open RimeCapped.Num

/-- A bound on e_n. -/
def enUp : ℚ := 1 + 1 / 2 ^ 31
/-- The numbers that the costs read: ln M, bounds on M from both sides, the order, the split and the threshold. -/
structure Setting where (l lo hi a R Γ : ℚ)
namespace Setting
variable (s : Setting)
def clip (v : ℚ) : ℚ := up (enUp * (plusUp v s.l + s.hi / 2 ^ 57))
/-- The two factors of the cost of a flag, from a bound y on a times its error. -/
def flagPower (y : ℚ) : ℚ := up (y * max 1 (1 / (s.lo - 1)))
def flag (y : ℚ) : ℚ := up (s.R * (y ^ 2 / (2 * (s.lo - 1)) * expUp (s.flagPower y)))
def bend (v : ℚ) : ℚ := up (bendUp v s.l s.a + s.a ^ 2 * s.hi ^ 2 / 2 ^ 114)
def release (c b : ℚ) : ℚ := up (s.R * max (min (expUp (2 * s.a * c) * enUp * b) (s.a * (c / (1 - c))) - s.Γ) 0)
/-- Computes a bound on ψ at the squared length v, tests the side conditions, and passes the bound on. -/
def psi (v : ℚ) (k : ℚ → Bool) : Bool :=
  fix (s.clip v) fun c => fix (up (s.a * (1 / 2 ^ 200 + enUp * c))) fun y => fix (s.flag y) fun f => fix (s.bend v) fun b =>
  fix (s.release c b) fun h => fix (expUp f) fun F =>
  decide (0 < v ∧ v ≤ 1 / 2 ∧ 0 < placeDown v s.l ∧ c ≤ 1 / 2 ∧ 0 ≤ b ∧ s.flagPower y < 2 ^ 64 ∧ f < 2 ^ 64 ∧ h < 2 ^ 64) &&
    fix (up (F - 1 + F * (expUp h - 1) / s.lo)) k
/-- Adds w z times the bound on ψ at the squared length v z, for z below n. -/
def walk (v w : ℕ → ℚ) (k : ℚ → Bool) : ℕ → ℚ → Bool
  | 0, acc => k acc
  | z + 1, acc => fix (v z) fun x => s.psi x fun g => decide (0 ≤ w z) && fix (up (acc + w z * g)) (walk v w k z)
end Setting

def rate (r : Ints) (z : ℕ) : ℚ := r.picked.rates.getD z 0
/-- The weight of ψ at level z after summation by parts. -/
def drop (r : Ints) : ℕ → ℚ
  | 0 => 1 - rate r 0
  | z + 1 => rate r z - rate r (z + 1)
/-- The check of a row. -/
def costsOk (r : Ints) : Bool :=
  fix (r.lm / 2 ^ 16) fun l => fix (up (expUp l)) fun hi => fix (down (expDown l)) fun lo =>
  decide (0 ≤ l ∧ l ≤ 1 ∧ 1 < lo ∧ 0 < r.picked.a ∧ r.picked.a ≤ 2 ^ 60 ∧ 0 < r.picked.R ∧ r.Qa ≤ 2 ^ 100 ∧ rate r 40 = 0 ∧ 0 ≤ r.shown.factor) &&
  Setting.walk ⟨l, lo, hi, r.picked.a, r.picked.R, r.picked.Γ0⟩ (fun z => r.square z / 2 ^ 24) (drop r) (fun S => decide (0 ≤ S ∧
    (r.Q * r.picked.Γ0 + (1 + 1 / 2 ^ 74) * (r.Qa * 4 / r.picked.R) * S) / r.picked.a + 1 / 2 ^ 100 ≤ r.shown.factor * lnTwoDown - 1 / 2 ^ 23)) 41 0
end RimeCapped.Rows
