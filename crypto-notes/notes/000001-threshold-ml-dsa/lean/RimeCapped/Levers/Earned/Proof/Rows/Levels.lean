import RimeCapped.Levers.Earned.Proof.Rows.Plan
/-! # Good matrices, the levels and rates of the key check, and J p_ok -/
namespace RimeCapped.Levers.Earned.Rows
open Real Finset Common Common.Smoothing Num RimeCapped.Rows

theorem widths : ∀ r ∈ rows, (0 < r.b1 ∧ r.b1 ≤ 1216) ∧ (0 < r.bA ∧ r.bA ≤ 64677) ∧ (0 < r.bB ∧ r.bB ≤ 64677) ∧ 0 < r.bW ∧ r.bW ≤ 64677 := by decide
theorem smooth : Smooth := fun r hr t n f => by
  obtain ⟨h1, hA, hB, hW⟩ := widths r hr
  exact Levers.Rows.smooth_of _ _ (le_share h1 (by norm_num) (by norm_num)) (le_share h1 (by norm_num) (by norm_num)) (le_share hA (by norm_num) (by norm_num))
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
theorem last_ok : ∀ r ∈ rows, 0 < r.fm ∧ slack r 40 < 2 ^ 64 ∧ 8 * (r.ng * 2 ^ 44) * (2 ^ 130 * meanUp r 40) ≤ 1 / 2 ^ 126 := by decide +kernel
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
  show 8 * (r.ng * 2 ^ 44 : ℝ) * (2 ^ 130 * meanRate (r.row t) ((r.row t).level 40)) ≤ _
  gcongr
theorem offers_le : Offers := fun r hr t => by
  have e : (r.L.toPNat' : ℕ) = r.L := PNat.toPNat'_coe (counts_pos r hr).2.2.1
  have h : ∃ ρ z J, Levers.Rows.check r.L (fun b => min ((r.edge b - r.d0) ^ 3) r.cap) r.S0 ρ z J = true := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [⟨_, _, _, Levers.Rows.check_24⟩, ⟨_, _, _, Levers.Rows.check_31⟩]
  obtain ⟨ρ, z, J, h⟩ := h
  rw [Levers.Rows.offers_eq (ρ := r.row t) rfl]
  exact share_le (L := r.L.toPNat') (fun b => ∑ p, min ((r.edge (b p).val - r.d0) ^ 3) r.cap ≤ r.S0)
    (Levers.Rows.check_sound (sc := fun b => min ((r.edge b - r.d0) ^ 3) r.cap) (e ▸ h))
end RimeCapped.Levers.Earned.Rows
