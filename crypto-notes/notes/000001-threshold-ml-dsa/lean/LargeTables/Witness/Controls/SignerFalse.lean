import LargeTables.Proof.Signer.Verdict.Threshold
import LargeTables.Proof.Signer.Verdict.Pass
import MoulinTables.Witness.FalseNumber

/-! # Control: a verdict on a false number reads the key -/
noncomputable section
namespace LargeTables.Witness.Controls.False
open Common Finset Classical Real MoulinTables MoulinTables.Threshold
open MoulinTables.Witness (steps_pos long_side le_circle long_met)
open MoulinCores (Chal bits)
open scoped ENNReal
variable (s : Pair) (c : Chal) (D : LargeTables.Long)

/-- The chance over U and the coin that the verdict bit j is 1, for the nonce x and the true number D. -/
def passAt (j : ℤ) (x : Pair) : ℝ≥0∞ := mean (unif (Fin (2 ^ 20))) fun U => Row.three.coin.toOuterMeasure
  {E | (LargeTables.Kit.mk (D - LargeTables.statistic s x c + 2 ^ 22 * U.val + 2 ^ 42 * E.1) U E).Passes j}
/-- The same in the mean over the nonce. -/
def passes (j : ℤ) : ℝ≥0∞ := mean Row.three.table (passAt s c D j)
/-- The level at the index j, as a share of the circle. -/
def levelAt (j : ℤ) : ℝ := j / 128 - D.val / 2 ^ 64
/-- A short shift of weighted length 1,500 or more. -/
abbrev Long := MoulinTables.Witness.Long

variable {s c D}
theorem passAt_le (j x) : passAt s c D j x ≤ 1 := mean_le_one _ fun _ => MoulinCores.Threshold.chance_le_one _ _
theorem passAt_eq (hν : ShortShift (shift c s)) (j : ℤ) (x : Pair) : ∃ τ : Fin (2 ^ 20) → ℤ,
    (∀ υ, |(τ υ : ℝ) / 2 ^ 22 - (levelAt D j - logRatio .three (shift c s) x / Row.three.circle)| ≤ 2.4e-7) ∧
    passAt s c D j x = mean (unif (Fin (2 ^ 20))) fun υ => Row.three.coin.toOuterMeasure {E | Row.three.At (τ υ) E} := by
  obtain ⟨T, δ, eT, d0, d1, e⟩ := Signer.Ends.statistic_off s x hν
  refine ⟨fun U => -((2 ^ 22 * U.val - (2 ^ 57 * j - D.val + T)) / 2 ^ 42), fun U => ?_, by simp only [passAt, eT, Signer.Ends.passes_iff]⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = 2 ^ 57 * j - D.val + T := ⟨_, rfl⟩
  beta_reduce
  rw [← ht]
  have u := U.2
  have a : t - 2 ^ 42 ≤ 2 ^ 42 * -((2 ^ 22 * (U.val : ℤ) - t) / 2 ^ 42) ∧ 2 ^ 42 * -((2 ^ 22 * (U.val : ℤ) - t) / 2 ^ 42) ≤ t + 2 ^ 42 := by omega
  generalize -((2 ^ 22 * (U.val : ℤ) - t) / 2 ^ 42) = τ at a
  have a₁ : (t : ℝ) - 2 ^ 42 ≤ 2 ^ 42 * τ := by exact_mod_cast a.1
  have a₂ : (2 ^ 42 * τ : ℝ) ≤ t + 2 ^ 42 := by exact_mod_cast a.2
  have tt : (t : ℝ) = 2 ^ 57 * j - D.val + T := by rw [ht]; push_cast; ring
  rw [levelAt, abs_le]
  generalize logRatio .three (shift c s) x / Row.three.circle = w at e
  constructor <;> linarith

/-- If the level lies just under zero, the verdict always passes under a zero shift, and fails with a chance of `2^-12` or more under a long one. -/
theorem level_left {j : ℤ} (lo : -0.008 ≤ levelAt D j) (hi : levelAt D j ≤ -1e-6) (s : Pair) :
    (shift c s = 0 → passes s c D j = 1) ∧ (Long (shift c s) → passes s c D j ≤ .ofReal (1 - 1 / 2 ^ 12)) := by
  have L0 := le_circle; have L1 := circle_le
  have top (τ) : Row.three.coin.toOuterMeasure {E | Row.three.At τ E} ≠ ⊤ :=
    ((MoulinCores.Threshold.chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  have w : (2 ^ 22 / Row.three.cells * Row.three.top : ℕ) = 2 ^ 15 * 123 ∧ (2 ^ 22 / Row.three.cells * Row.three.k₀ : ℕ) = 2 ^ 15 * 4 := by decide
  constructor
  · intro h
    rw [passes, mean_congr _ (g' := fun _ => 1) fun x _ => ?_, mean_const]
    obtain ⟨τ, e, b⟩ := passAt_eq (D := D) (show ShortShift (shift c s) by rw [h]; simp [ShortShift, size]) j x
    rw [b, mean_congr _ (g' := fun _ => 1) fun υ _ => ?_, mean_const]
    have e := abs_le.1 (e υ)
    rw [h, show logRatio .three 0 x = 0 by simp [logRatio], zero_div] at e
    have t0 : τ υ ≤ 0 := by have : (τ υ : ℝ) ≤ 0 := by linarith [e.2]
                            exact_mod_cast this
    have t1 : -(2 ^ 15 * 4) ≤ τ υ := by have : (-(2 ^ 15 * 4) : ℝ) ≤ τ υ := by linarith [e.1]
                                        exact_mod_cast this
    rw [← ENNReal.ofReal_toReal (top _), (chance_at coinTail .three (τ := τ υ) (t0.trans (Int.natCast_nonneg _))).2.2 (by rw [w.2]; exact t1) t0,
      ENNReal.ofReal_one]
  · rintro ⟨hν, long⟩
    have key (x : Pair) : passAt s c D j x + .ofReal 0.0069 * ind (logRatio .three (shift c s) x ≤ -0.019) ≤
        1 + ind (logRatio .three (shift c s) x < -Row.three.farEnd 0) := by
      have one : passAt s c D j x ≤ 1 := passAt_le j x
      by_cases f : logRatio .three (shift c s) x < -Row.three.farEnd 0
      · rw [ind_pos f]
        exact add_le_add one (mul_le_one' (ENNReal.ofReal_le_one.2 (by norm_num)) (ind_le_one _))
      by_cases hx : logRatio .three (shift c s) x ≤ -0.019
      swap
      · rw [ind_neg hx, mul_zero, add_zero]; exact one.trans le_self_add
      obtain ⟨τ, e, b⟩ := passAt_eq (D := D) hν j x
      rw [ind_pos hx, mul_one, b]
      refine le_add_right ((add_le_add (mean_le _ (c := .ofReal 0.9931) fun υ _ => ?_) le_rfl).trans ?_)
      · have e := abs_le.1 (e υ)
        have lv : 0 ≤ Row.three.level := by have := (steps_pos .three).1; rw [Row.level]; positivity
        have b14 := MoulinCores.bits_pos 14
        rw [Row.farEnd, not_lt, show (Row.three.top : ℝ) = 123 by norm_num [Row.top, Row.cells, Row.k₀],
          show (Row.three.cells : ℝ) = 128 by norm_num [Row.cells]] at f
        clear b hν long
        generalize logRatio .three (shift c s) x = θ at e f hx
        have e' : θ = θ / Row.three.circle * Row.three.circle := by field_simp
        generalize θ / Row.three.circle = u at e e'
        have t1 : τ υ ≤ 2 ^ 15 * 123 := by
          have : -(123 / 128) ≤ u := le_of_mul_le_mul_right (by linarith) (show 0 < Row.three.circle by linarith)
          have : (τ υ : ℝ) ≤ 2 ^ 15 * 123 := by linarith [e.2]
          exact_mod_cast this
        have u := (chance_at coinTail .three (τ := τ υ) (by rw [w.1]; exact t1)).1
        have x1 : exp (-(τ υ * Row.three.circle / 2 ^ 22)) ≤ 0.99305 := by
          refine (exp_le_exp.2 (show _ ≤ (-0.007 : ℝ) by nlinarith [e.1])).trans ?_
          have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -0.007) (by norm_num [abs_le]))).2
          norm_num at this ⊢; linarith
        rw [← ENNReal.ofReal_toReal (top _)]
        exact ENNReal.ofReal_le_ofReal (u.trans (by nlinarith [tail_le, MoulinCores.bits_pos Row.three.tailBits]))
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; exact ENNReal.ofReal_le_one.2 (by norm_num)
    have all := mean_mono Row.three.table fun x _ => key x
    rw [mean_add, mean_add, mean_mul, mean_const, mean_ind _ fun x => logRatio .three (shift c s) x < -Row.three.farEnd 0] at all
    have all := le_trans (add_le_add le_rfl (mul_le_mul_right (long_side hν long) _))
      (all.trans (add_le_add le_rfl (Moment.far_le (r := .three) hν (ω₀ := 0) (by norm_num [Row.mostWide]))))
    have b : bits Row.three.farBits = 1 / 2 ^ 160 := by rw [show Row.three.farBits = (160 : ℕ) by norm_num [Row.farBits]]; exact MoulinCores.bits_natCast 160
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (MoulinCores.bits_pos _).le] at all
    refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top all).trans ?_
    rw [← ENNReal.ofReal_sub _ (by norm_num), b]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Each cell is the index of some number. -/
theorem exists_index (j : ℤ) : ∃ D' : LargeTables.Long, (LargeTables.index D' - j) % 128 = 0 := by
  obtain ⟨t, t0, ht⟩ : ∃ t : ℕ, t < 128 ∧ (46 + t - j) % 128 = 0 := ⟨((j - 46) % 128).toNat, by omega, by omega⟩
  refine ⟨(2 ^ 57 * t : ℕ), ?_⟩
  have : LargeTables.index (2 ^ 57 * t : ℕ) = 46 + t := by
    rw [LargeTables.index, ZMod.val_cast_of_lt (by omega), Signer.constants.2, Int.ceil_eq_iff]
    push_cast
    constructor <;> [rw [lt_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith
  rw [this, ht]

/-- **Control.** Let the verdict be read at a reported number D' with no test of its truth. For each true number D, some D' that reads no key makes the verdict
pass for sure under each key with a zero shift, and fail with a chance of 2^-12 or more under each key with a long shift. One fit challenge has both kinds of keys.
So the test of the keepers is needed. This parts the zero key from keys with long shifts, and not two likely keys. -/
theorem false_number : (∀ (c : Chal) (D : LargeTables.Long), ∃ D' : LargeTables.Long, ∀ s, (shift c s = 0 → passes s c D (LargeTables.index D') = 1) ∧
    (Long (shift c s) → passes s c D (LargeTables.index D') ≤ .ofReal (1 - 1 / 2 ^ 12))) ∧
    ∃ c s, Fit c ∧ shift c 0 = 0 ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ KeyTest s ∧ Long (shift c s) := by
  refine ⟨fun c D => ?_, long_met⟩
  set j := ⌊128 * ((D.val : ℝ) / 2 ^ 64 - 1e-6)⌋
  obtain ⟨D', h⟩ := exists_index j
  have a : (j : ℝ) ≤ 128 * ((D.val : ℝ) / 2 ^ 64 - 1e-6) := Int.floor_le _
  have b : 128 * ((D.val : ℝ) / 2 ^ 64 - 1e-6) < j + 1 := Int.lt_floor_add_one _
  have e (κ : LargeTables.Kit) : κ.Passes (LargeTables.index D') ↔ κ.Passes j := by simp only [LargeTables.Kit.Passes]; omega
  refine ⟨D', fun s => ?_⟩
  have : passes s c D (LargeTables.index D') = passes s c D j := by unfold passes passAt; simp only [e]
  rw [this]
  exact level_left (by rw [levelAt]; linarith) (by rw [levelAt]; linarith) s

end LargeTables.Witness.Controls.False
