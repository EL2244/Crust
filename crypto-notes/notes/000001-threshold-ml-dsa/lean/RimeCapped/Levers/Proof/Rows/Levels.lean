import RimeCapped.Levers.Proof.Rows.Plan
/-! # Good matrices, and the levels and rates of the key check -/
namespace RimeCapped.Levers.Rows
open Real Finset Common Common.Smoothing Num RimeCapped.Rows

theorem widths : ∀ r ∈ rows, (0 < r.b1 ∧ r.b1 ≤ 1216) ∧ (0 < r.bA ∧ r.bA ≤ 64677) ∧ (0 < r.bB ∧ r.bB ≤ 64677) ∧ 0 < r.bW ∧ r.bW ≤ 64677 := by decide
/-- The bound for any row and choices whose smoothed variances are at least 126,000,000 and 2,380,000. -/
theorem smooth_of (ρ : Row) (κ : Choice) (h0 : 126000000 ≤ κ.ζ * ρ.V0) (h1 : 126000000 ≤ κ.ζ * ρ.V1) (hA : 2380000 ≤ κ.ζ * ρ.VA)
    (hB : 2380000 ≤ κ.ζ * ρ.VB) (hW : 2380000 ≤ κ.ζ * ρ.VW) (hε : 1 / 2 ^ 1500 ≤ κ.ε) :
    mean (unif Common.Mat) (fun A => ind ¬ Good ρ κ A) ≤ .ofReal (1 / 2 ^ 300) := by
  have split : (1 / 2 ^ 1800 : ℝ) = 1 / 2 ^ 300 * (1 / 2 ^ 1500) := by rw [div_mul_div_comm, one_mul, ← pow_add]
  refine markov_unif (fun A => epsA A 126000000 2380000) (fun A => epsA_nonneg A (by norm_num) (by norm_num)) _
    (b := 1 / 2 ^ 1500) (by positivity) (fun A hA' I => (le_trans (epsM_mono _ ?_ ?_) hA').trans hε)
    (((mean_eps_le (by norm_num)).trans avgBound_le).trans_eq split)
  all_goals
    have a1 : ∀ i, (126000000 : ℝ) ≤ κ.ζ * ρ.var1 i := fun i => by unfold Row.var1; split_ifs; exacts [h0, h1]
    have a2 : ∀ p, (2380000 : ℝ) ≤ κ.ζ * Row.var I p := fun p => by unfold Row.var Row.byRow; split_ifs; exacts [hB, hA, hW]
    rintro (i | i)
  exacts [dualVar_pos (lt_of_lt_of_le (by norm_num) (a1 _)), dualVar_pos (lt_of_lt_of_le (by norm_num) (a2 _)),
    dualVar_anti (by norm_num [blocks]) (a1 _), dualVar_anti (by norm_num [blocks]) (a2 _)]
theorem smooth : Smooth := fun r hr t n f => by
  obtain ⟨h1, hA, hB, hW⟩ := widths r hr
  exact smooth_of _ _ (le_share h1 (by norm_num) (by norm_num)) (le_share h1 (by norm_num) (by norm_num)) (le_share hA (by norm_num) (by norm_num))
    (le_share hB (by norm_num) (by norm_num)) (le_share hW (by norm_num) (by norm_num)) le_rfl

/-- The exponent and an upper bound for the mean rate above level z. -/
def slack (r : Ints) (z : ℕ) : ℚ := r.nr / 2 ^ 16 - r.chi * (r.square z / 2 ^ 24)
def meanUp (r : Ints) (z : ℕ) : ℚ := 2 * expUp (slack r z) / (r.fm / 2 ^ r.fe)
theorem meanRate_le {r : Ints} (t : Programs r) (z : ℕ) (hf : 0 < r.fm) (h : slack r z < 2 ^ 64) :
    meanRate (r.row t) ((r.row t).level z) ≤ meanUp r z := by
  have f0 : (0 : ℝ) < r.fm / 2 ^ r.fe := by positivity
  have e : (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * √(r.square z / 2 ^ 24) ^ 2 : ℝ) = slack r z - log (r.fm / 2 ^ r.fe) := by
    rw [sq_sqrt (by positivity), slack]; push_cast; ring
  have k := exp_le_expUp h
  show 2 * exp (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * √(r.square z / 2 ^ 24) ^ 2) ≤ _
  rw [e, exp_sub, exp_log f0, meanUp]
  push_cast
  rw [mul_div_assoc]
  gcongr
/-- The test of one level. -/
def LevelOk (r : Ints) (z : ℕ) : Prop := let p := r.picked.rates.getD z 0; let c := r.counts.getD z 0
  r.square z ≤ r.square (z + 1) ∧ 0 < p ∧ p ≤ 1 ∧ c < 2 ^ 32 ∧ r.nc < 2 ^ 32 ∧ 0 < r.fm ∧ slack r z < 2 ^ 64 ∧
    tailUp r.nc c p * min 1 (meanUp r z / p) ≤ 1 / 2 ^ 130
instance (r : Ints) (z : ℕ) : Decidable (LevelOk r z) := by unfold LevelOk; infer_instance
theorem levels_ok : ∀ r ∈ rows, ∀ z < 40, LevelOk r z := by decide +kernel
theorem last_ok : ∀ r ∈ rows, 0 < r.fm ∧ slack r 40 < 2 ^ 64 ∧ 8 * (r.ng * r.Qa) * (2 ^ 130 * meanUp r 40) ≤ 1 / 2 ^ 126 := by decide +kernel
theorem levels : Levels := by
  intro r hr t n f ρ κ z hz
  obtain ⟨h1, p0, p1, hc, hn, hf, hs, h⟩ := levels_ok r hr z hz
  have m := meanRate_le t z hf hs
  have b := binomial_le_tailUp hc hn p0.le p1
  have h' := (Rat.cast_le (K := ℝ)).2 h
  have p0' : (0 : ℝ) < (r.picked.rates.getD z 0 : ℚ) := by exact_mod_cast p0
  have p1' : ((r.picked.rates.getD z 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p1
  refine ⟨sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)), p0', p1', ?_⟩
  push_cast at h'
  refine le_trans (mul_le_mul b (min_le_min_left _ (div_le_div_of_nonneg_right m p0'.le)) (le_min zero_le_one ?_) ?_) h'
  · exact div_nonneg (by unfold meanRate; positivity) p0'.le
  · exact (binomial_nonneg _ _ p0'.le p1').trans b
theorem last : Last := by
  intro r hr t
  obtain ⟨hf, hs, h⟩ := last_ok r hr
  have m := meanRate_le t 40 hf hs
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  refine le_trans ?_ h'
  show 8 * (r.ng * r.Qa : ℝ) * (2 ^ 130 * meanRate (r.row t) ((r.row t).level 40)) ≤ _
  gcongr
end RimeCapped.Levers.Rows
