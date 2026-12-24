import RimeCapped.Proof.Any.Rows.Plan
import RimeCapped.Proof.Rows.BinomialBound
/-! # The program that tests the levels and rates of the check on rests -/
namespace RimeCapped.Any.Rows
open Real Finset RimeCapped.Num RimeCapped.Rows

/-- A level, computed by a bound on the root and a bound d on ν_δ. -/
def levelBy (root : ℚ → ℚ) (d : ℚ) (r : Ints) (z : ℕ) : ℚ :=
  if z < r.counts.length then fix ((r.lv + z * r.dl : ℕ) / 2 ^ 24) root + d else fix (r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) root
theorem level_mem {r : Ints} (t : Tests r) (z : ℕ) : (levelBy sqrtDown (sqrtDown r.rounding) r z : ℝ) ≤ (r.row t).level z ∧
    (r.row t).level z ≤ levelBy sqrtUp (sqrtUp r.rounding) r z := by
  simp only [levelBy, fix_eq]
  split_ifs
  · have a := sqrtDown_le ((r.lv + z * r.dl : ℕ) / 2 ^ 24); have b := sqrt_le_sqrtUp ((r.lv + z * r.dl : ℕ) / 2 ^ 24)
    have e : ((((r.lv + z * r.dl : ℕ) : ℚ) / 2 ^ 24 : ℚ) : ℝ) = (r.lv + z * r.dl) / 2 ^ 24 := by push_cast; rfl
    rw [e] at a b
    rw [Rat.cast_add, Rat.cast_add]
    exact ⟨add_le_add a (sqrtDown_le _), add_le_add b (sqrt_le_sqrtUp _)⟩
  · have a := sqrtDown_le (r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24)
    have b := sqrt_le_sqrtUp (r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24)
    push_cast at a b
    exact ⟨a, b⟩

/-- An upper bound for the mean rate above a length of at least x. -/
def meanUp (r : Ints) (x : ℚ) : ℚ := 2 * expUp (r.nr / 2 ^ 16 - r.chi * x ^ 2) / (r.fm / 2 ^ r.fe)
theorem meanRate_le {r : Ints} (t : Tests r) {x : ℚ} {ν : ℝ} (x0 : 0 ≤ x) (l : x ≤ ν) (hf : 0 < r.fm) (h : r.nr < 2 ^ 64) :
    meanRate (r.row t) ν ≤ meanUp r x := by
  have f0 : (0 : ℝ) < r.fm / 2 ^ r.fe := by positivity
  have x0' : (0 : ℝ) ≤ x := by exact_mod_cast x0
  have small : (r.nr / 2 ^ 16 - r.chi * x ^ 2 : ℚ) < 2 ^ 64 := by
    have a : (r.nr : ℚ) < 2 ^ 64 := by exact_mod_cast h
    have b : (0 : ℚ) ≤ r.chi * x ^ 2 := by positivity
    have c : (0 : ℚ) ≤ r.nr := Nat.cast_nonneg _
    linarith
  have k := exp_le_of_le (y := r.nr / 2 ^ 16 - r.chi * ν ^ 2) (by push_cast; gcongr) small
  show 2 * exp (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * ν ^ 2) ≤ _
  rw [sub_right_comm, exp_sub, exp_log f0, meanUp]
  push_cast
  rw [mul_div_assoc]
  gcongr

/-- The test of one level, and of all levels of a row. -/
def levelOk (r : Ints) (d d' : ℚ) (z : ℕ) : Bool := fix (r.picked.rates.getD z 0) fun p => fix (levelBy sqrtDown d r z) fun x =>
  decide (levelBy sqrtUp d' r z ≤ levelBy sqrtDown d r (z + 1) ∧ 0 < p ∧ p ≤ 1 ∧ r.counts.getD z 0 < 2 ^ 32 ∧ 0 ≤ x ∧
    tailUp r.nc (r.counts.getD z 0) p * min 1 (meanUp r x / p) ≤ 1 / 2 ^ (130 + r.shape.ℓ))
def levelsOk (r : Ints) : Bool := fix r.rounding fun u => fix (sqrtDown u) fun d => fix (sqrtUp u) fun d' => (List.range 40).all (levelOk r d d')
end RimeCapped.Any.Rows
