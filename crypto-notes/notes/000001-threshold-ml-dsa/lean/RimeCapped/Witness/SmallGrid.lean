import RimeCapped.Proof.BasicsGrid
/-! # The normaliser of a grid lies under that of a lattice

Each gap of the grid is at least its step. A lattice of this step through the grid point nearest to a gives each grid point a partner that is no
further from a. -/
noncomputable section
namespace RimeCapped
open Classical Finset Real Common
open scoped ENNReal

theorem dens_anti {v x y : ℝ} (hv : 0 < v) (h : |x| ≤ |y|) : dens v y ≤ dens v x := by
  have := sq_le_sq.2 h
  exact div_le_div_of_nonneg_right (exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by positivity)
theorem onGrid_int {d : ℕ} {g : ℤ} : OnGrid d g ↔ (d : ℤ) ∣ g % 8380417 ∧ g % 8380417 < 8380416 := by
  have e : (((g : Fq).val : ℕ) : ℤ) = g % 8380417 := ZMod.val_intCast g
  rw [OnGrid, ← e, Int.natCast_dvd_natCast]
  exact and_congr_right fun _ => by simp only [q]; omega
/-- Some point of a set of integers lies nearest to a. -/
theorem exists_nearest {G : Set ℤ} (h : 0 ∈ G) (a : ℝ) : ∃ g₀ ∈ G, ∀ g ∈ G, |g₀ - a| ≤ |(g : ℝ) - a| := by
  have fin : {g ∈ G | |(g : ℝ) - a| ≤ |((0 : ℤ) : ℝ) - a|}.Finite := by
    refine (Set.finite_Icc ⌊a - |a|⌋ ⌈a + |a|⌉).subset fun g hg => ?_
    have := abs_le.1 hg.2
    simp only [Int.cast_zero, zero_sub, abs_neg] at this
    exact ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩
  obtain ⟨g₀, m, min⟩ := Set.exists_min_image _ (fun g : ℤ => |(g : ℝ) - a|) fin ⟨0, h, le_rfl⟩
  exact ⟨g₀, m.1, fun g hg => (le_total _ _).elim (fun l => min g ⟨hg, l⟩) m.2.trans⟩
theorem lattice_sum {v s : ℝ} {d : ℕ} (hd : 0 < d) (hs : 0 < s) (h : (s * d) ^ 2 ≤ v) (u : ℝ) :
    ∑' k : ℤ, ENNReal.ofReal (dens v (d * k - u)) ≤ .ofReal ((1 + Gauss.delta s) / d) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h
  have r0 : 0 < √v / d := by positivity
  have e (k : ℤ) : dens v (d * k - u) = Gauss.rho (√v / d) (k - u / d) / √(2 * π * v) := by
    rw [dens, Gauss.rho, div_pow, sq_sqrt hv.le]; congr 2; field_simp
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (Gauss.rho_pos _ _).le (sqrt_nonneg _)) ((Gauss.summable_rho r0 _).div_const _), tsum_div_const]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (Gauss.theta_mem hs (a := s) (s := √v / d) ((le_div_iff₀ d0).2 (le_sqrt_of_sq_le h)) (u / d)).2
  rw [div_le_iff₀ (by positivity), sqrt_mul (by positivity)]
  exact this.trans_eq (by field_simp)
theorem normaliser_le {v s : ℝ} {d : ℕ} (hd : d ∣ 8380416) (hs : 0 < s) (h : (s * d) ^ 2 ≤ v) (a : ℝ) :
    normaliser d v a ≤ (1 + Gauss.delta s) / d := by
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h
  obtain ⟨g₀, m₀, near⟩ := exists_nearest (G := {g : ℤ | OnGrid d g}) (onGrid_int.2 (by simp)) a
  have dvd {g : ℤ} (m : OnGrid d g) : (d : ℤ) ∣ g - g / 8380417 := by
    have : g - g / 8380417 = 8380416 * (g / 8380417) + g % 8380417 := by omega
    rw [this]; exact dvd_add (Dvd.dvd.mul_right (by exact_mod_cast hd) _) (onGrid_int.1 m).1
  let f (g : {g : ℤ | OnGrid d g}) : ℤ := ((g.1 - g.1 / 8380417) - (g₀ - g₀ / 8380417)) / d
  have hf (g : {g : ℤ | OnGrid d g}) : d * f g = (g.1 - g.1 / 8380417) - (g₀ - g₀ / 8380417) :=
    Int.mul_ediv_cancel' (dvd_sub (dvd g.2) (dvd m₀))
  have inj : Function.Injective f := fun g g' e => Subtype.ext <| by
    have e1 := hf g; have e2 := hf g'; rw [e] at e1
    have := (onGrid_int.1 g.2).2; have := (onGrid_int.1 g'.2).2
    omega
  rw [← ENNReal.ofReal_le_ofReal_iff (by have := Gauss.delta_nonneg s; positivity), ofReal_normaliser hv]
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective inj _).trans (lattice_sum d0 hs h (a - g₀)))
  refine (tsum_subtype {g : ℤ | OnGrid d g} fun g => ENNReal.ofReal (dens v (g - a))).symm.trans_le (ENNReal.tsum_le_tsum fun g => ?_) |>.trans' ?_
  · refine ENNReal.ofReal_le_ofReal (dens_anti hv ?_)
    have n := near g g.2
    have b : (g₀ ≤ g₀ + d * f g ∧ g₀ + d * f g ≤ g) ∨ (g.1 ≤ g₀ + d * f g ∧ g₀ + d * f g ≤ g₀) := by rw [hf]; omega
    have b : ((g₀ : ℝ) ≤ g₀ + d * f g ∧ (g₀ : ℝ) + d * f g ≤ g.1) ∨ ((g.1 : ℝ) ≤ g₀ + d * f g ∧ (g₀ : ℝ) + d * f g ≤ g₀) := by exact_mod_cast b
    have := le_abs_self ((g₀ : ℝ) - a); have := neg_abs_le ((g₀ : ℝ) - a)
    have := le_abs_self ((g.1 : ℝ) - a); have := neg_abs_le ((g.1 : ℝ) - a)
    rcases b with b | b <;> exact abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩
  · exact le_of_eq (tsum_congr fun g => by simp [Set.indicator])
theorem delta_small : Gauss.delta (3 / 4) ≤ 1 / 2 ^ 14 := by
  have h1 := Gauss.pi_sq_gt
  have h2 := log_two_lt_d9
  have : Gauss.delta (3 / 4) ≤ (2 : ℝ) ^ (-(14 : ℝ)) := by apply Gauss.delta_le_rpow (by norm_num) <;> nlinarith
  refine this.trans_eq ?_
  rw [rpow_neg zero_le_two, one_div]; norm_num
end RimeCapped
