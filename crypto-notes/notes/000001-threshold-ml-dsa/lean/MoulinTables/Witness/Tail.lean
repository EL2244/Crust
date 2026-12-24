import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Verdict

/-! # Control: a last value of `E_hi` without the tail -/
noncomputable section
namespace MoulinTables.Witness
open Common Finset Classical Real MoulinTables.Coin
open MoulinCores (byMass restAtZero nearest bits)
open MoulinCores.CoinCheck (byMass_toReal sum_restAtZero)

/-- The ratio of `E_hi` on the row for three rounds. -/
def cellRatio : ℝ := exp (-(Row.three.circle / 128))
/-- The masses of `E_hi`, where the last value holds its own share alone. -/
def cutMasses : Fin (123 + 1) → ℕ := restAtZero 51 fun j => nearest (2 ^ 51 * cellRatio ^ j.val * (1 - cellRatio))
/-- The coin with these masses. -/
def cutCoin : PMF (ℕ × ℕ) := do
  let b ← unif (Fin 2); let lo ← Row.three.above 1 Row.three.digits; let hi ← byMass cutMasses
  pure (b.val + lo, hi.val)
/-- The chance that the changed coin reaches `y`, over the value `exp(-y L/2^22)` that the test needs. -/
def cutShare (y : ℕ) : ℝ := (cutCoin.toOuterMeasure {E | y ≤ Row.three.total E}).toReal / exp (-(y * Row.three.circle / 2 ^ 22))

theorem le_circle : 1.489 ≤ Row.three.circle := by norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
theorem high_eq : Row.three.highMasses = restAtZero (n := 123) 51 fun j => nearest (2 ^ 51 * cellRatio ^ j.val * if j.val = 123 then 1 else 1 - cellRatio) := by
  rw [Row.highMasses, show 44 + Nat.log 2 Row.three.cells = 51 by decide +kernel]
  congr 1; funext j
  rw [cellRatio, show (2 ^ 44 * Row.three.cells : ℝ) = 2 ^ 51 by norm_num [Row.cells, Row.k₀],
    show (Row.three.cells : ℝ) = 128 by norm_num [Row.cells, Row.k₀]]
  rfl
theorem nearest_mem {x : ℝ} (h : 0 ≤ x) : x - 1 / 2 ≤ nearest x ∧ nearest x ≤ x + 1 / 2 :=
  ⟨by have := Nat.lt_floor_add_one (x + 1 / 2); rw [nearest]; linarith, Nat.floor_le (by linarith)⟩

theorem cut_tail {y : ℕ} (h0 : 2 ^ 15 ≤ y) (h1 : y ≤ 2 ^ 15 * 123) :
    |(cutCoin.toOuterMeasure {E | y ≤ Row.three.total E}).toReal -
      ((Row.three.coin.toOuterMeasure {E | y ≤ Row.three.total E}).toReal - cellRatio ^ 124)| ≤ 1 / 2 ^ 51 := by
  have r0 : 0 < cellRatio := exp_pos _
  have r1 : cellRatio ≤ 1 := exp_le_one_iff.2 (by have := le_circle; linarith)
  set w : Fin (123 + 1) → ℕ := fun j => nearest (2 ^ 51 * cellRatio ^ j.val * if j.val = 123 then 1 else 1 - cellRatio) with hw
  set w' : Fin (123 + 1) → ℕ := fun j => nearest (2 ^ 51 * cellRatio ^ j.val * (1 - cellRatio)) with hw'
  have tot : ∑ j, restAtZero 51 w j = 2 ^ 51 := high_eq ▸ (totals .three).2.2
  have le (j) : w' j ≤ w j := by
    have := mul_pos (pow_pos r0 j.val) r0
    refine Nat.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    split_ifs <;> linarith
  have tot' : ∑ j, cutMasses j = 2 ^ 51 := by
    refine sum_restAtZero _ _ ((sum_le_sum fun j _ => le j).trans ?_)
    rw [← tot]
    exact (sum_le_sum fun j hj => (if_neg (mem_filter.1 hj).2).ge).trans (sum_le_sum_of_subset (subset_univ _))
  have m (j : Fin (123 + 1)) (hj : j ≠ 0) : (byMass (restAtZero 51 w) j).toReal = w j / 2 ^ 51 ∧ (byMass cutMasses j).toReal = w' j / 2 ^ 51 := by
    rw [byMass_toReal _ tot (by positivity), byMass_toReal _ tot' (by positivity), cutMasses, restAtZero, restAtZero, if_neg hj, if_neg hj]
    simp only [Nat.cast_pow, Nat.cast_ofNat, hw', and_self]
  have same (j : Fin (123 + 1)) (hj : j ≠ 0) (hj' : j ≠ Fin.last _) : (byMass (restAtZero 51 w) j).toReal = (byMass cutMasses j).toReal := by
    rw [(m j hj).1, (m j hj).2, hw, hw']
    simp only [if_neg fun e : j.val = 123 => hj' (Fin.ext e)]
  have last : |(byMass (restAtZero 51 w) (Fin.last _)).toReal - (byMass cutMasses (Fin.last _)).toReal - cellRatio ^ 124| ≤ 1 / 2 ^ 51 := by
    have p := pow_pos r0 123
    have a := nearest_mem (x := 2 ^ 51 * cellRatio ^ 123 * 1) (by positivity)
    have b := nearest_mem (x := 2 ^ 51 * cellRatio ^ 123 * (1 - cellRatio)) (mul_nonneg (by positivity) (by linarith))
    rw [(m _ (by decide)).1, (m _ (by decide)).2, hw, hw', pow_succ cellRatio 123]
    simp only [Fin.val_last, if_true]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have lo : ∀ x ∈ (low .three).support, x < 2 ^ 15 := (near_low .three).1
  have form (d : PMF (Fin (123 + 1))) : (((low .three).bind fun x => d.map fun j => (x, j.val)).toOuterMeasure {E | y ≤ Row.three.total E}).toReal =
      tail (atop (low .three) (2 ^ 15) d) y := by
    rw [tail, atop, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]; rfl
  have e1 : cutCoin = (low .three).bind fun x => (byMass cutMasses).map fun j => (x, j.val) := by
    change (unif (Fin 2)).bind (fun b => (Row.three.above 1 Row.three.digits).bind fun y => (byMass cutMasses).bind fun j =>
      PMF.pure (b.val + y, j.val)) = _
    simp only [Coin.low, under, atop, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, zero_add, one_mul]
    rfl
  have e2 : Row.three.coin = (low .three).bind fun x => (byMass (restAtZero 51 w)).map fun j => (x, j.val) := by rw [coin_eq, high_eq]; rfl
  rw [e1, e2, form, form]
  obtain ⟨a, b, hb, rfl⟩ : ∃ (a : Fin (123 + 1)) (b : ℕ), b < 2 ^ 15 ∧ y = 2 ^ 15 * a + b :=
    ⟨⟨y / 2 ^ 15, by omega⟩, y % 2 ^ 15, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  have a0 : a ≠ 0 := fun e => by rw [e] at h0; simp at h0; omega
  rw [tail_atop lo _ a hb, tail_atop lo _ a hb, abs_sub_comm]
  refine le_trans (le_of_eq (congrArg _ ?_)) last
  by_cases e : a = Fin.last _
  · obtain rfl : b = 0 := by rw [e, Fin.val_last] at h1; omega
    have none (d : PMF (Fin (123 + 1))) : from' d (a + 1) = 0 := sum_eq_zero fun j hj => by
      have := (mem_filter.1 hj).2; rw [e, Fin.val_last] at this; omega
    rw [none, none, tail_zero, e]; ring
  · have : from' (byMass (restAtZero 51 w)) (a + 1) - from' (byMass cutMasses) (a + 1) =
        (byMass (restAtZero 51 w) (Fin.last _)).toReal - (byMass cutMasses (Fin.last _)).toReal := by
      rw [from', from', ← sum_sub_distrib]
      refine sum_eq_single_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩) fun j hj hj' => sub_eq_zero.2 (same j ?_ hj')
      · have := a.2; have : a.val ≠ 123 := fun h => e (Fin.ext h); rw [Fin.val_last]; omega
      · rintro rfl; simpa using (mem_filter.1 hj).2
    rw [same a a0 e]; linarith

/-- **Control.** Let the last value of `E_hi` hold its own share alone, on the row for three rounds. From the end of the first cell (`y = 2^15`) up to `2^10`
before the last value, the tail of this coin lies under `0.77 exp(-y L/2^22)`. From there up to the last value, two thresholds that lie `2^10` or more apart have shares that differ by `2^-14` or more. So no public number
in place of `p̄` gives both chances. -/
theorem tail_needed {y y' : ℕ} (h0 : 2 ^ 15 ≤ y) (h : y + 2 ^ 10 ≤ y') (h1 : y' ≤ 2 ^ 15 * 123) :
    cutShare y ≤ 0.77 ∧ cutShare y' + 1 / 2 ^ 14 ≤ cutShare y := by
  have L0 := le_circle; have L1 := Threshold.circle_le
  have share {z : ℕ} (z0 : 2 ^ 15 ≤ z) (z1 : z ≤ 2 ^ 15 * 123) :
      |cutShare z - (1 - cellRatio ^ 124 * exp (z * Row.three.circle / 2 ^ 22))| ≤ 1e-13 := by
    have c := abs_le.1 (cut_tail z0 z1)
    have t := abs_le.1 (((coinTail .three).2 z z1).trans Threshold.tail_le)
    have z2 : (z : ℝ) ≤ 2 ^ 15 * 123 := by exact_mod_cast z1
    have u : exp (z * Row.three.circle / 2 ^ 22) ≤ 8 := by
      refine (exp_le_exp.2 (show _ ≤ (2 : ℕ) * (1 : ℝ) by push_cast; nlinarith)).trans ?_
      rw [exp_nat_mul]; nlinarith [exp_one_lt_d9, exp_pos 1]
    have p := exp_pos (z * Row.three.circle / 2 ^ 22)
    rw [cutShare, exp_neg, div_inv_eq_mul] at *
    rw [abs_le]; constructor <;> nlinarith [c.1, c.2, t.1, t.2]
  have a := abs_le.1 (share h0 (by omega)); have b := abs_le.1 (share (z := y') (by omega) h1)
  have y0 : (2 ^ 15 : ℝ) ≤ y := by exact_mod_cast h0
  have y1 : (y : ℝ) + 2 ^ 10 ≤ y' := by exact_mod_cast h
  have low : 0.231 ≤ cellRatio ^ 124 * exp (y * Row.three.circle / 2 ^ 22) := by
    rw [cellRatio, ← exp_nat_mul, ← exp_add]
    refine le_trans ?_ (exp_le_exp.2 (show (8 : ℕ) * (-0.18 : ℝ) ≤ _ by push_cast; nlinarith))
    rw [exp_nat_mul]
    have := sum_le_exp_of_nonneg (x := 0.18) (by norm_num) 1
    refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (0.834 : ℝ) ≤ exp (-0.18) from ?_) 8)
    have := exp_bound (x := -0.18) (by norm_num [abs_le]) (n := 3) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial, abs_le] at this ⊢; linarith [this.1]
  have step : cellRatio ^ 124 * exp (y * Row.three.circle / 2 ^ 22) * (1 + 0.00036) ≤ cellRatio ^ 124 * exp (y' * Row.three.circle / 2 ^ 22) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos (exp_pos _) _).le
    refine (mul_le_mul_of_nonneg_left ((add_comm _ _).le.trans (add_one_le_exp _)) (exp_pos _).le).trans ?_
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

end MoulinTables.Witness
