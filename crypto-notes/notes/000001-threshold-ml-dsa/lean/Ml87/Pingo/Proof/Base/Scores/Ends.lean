import Ml87.Pingo.Proof.Base.Scores.Shells
-- A copy of `Pingo.Scores.Proof.Ends`, cut to what is used here.
/-! # The ends of the shells in dimension 257, and the floor at 8 -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Filter Glaze
open scoped ENNReal Topology

/-- The uncut tail chance at the end of shell `l`. -/
def level (l : ℕ) : ℚ := 2⁻¹ ^ 86 + (1 - 2⁻¹ ^ 86) * (start (l + 1) / 2 ^ 32)

theorem level_cast (l : ℕ) : (level l : ℝ) = cut + (1 - cut) * chance (l + 1) := by
  rw [level, cut, chance, ranks, Nat.cast_pow]; push_cast; rfl

theorem checked : ∀ l < 16, let r : ℚ := ends l / 2 ^ 12; let s : ℚ := (ends l - 1) / 2 ^ 12
    2 ≤ s ∧ r ≤ 64 ∧ 0 ≤ level l ∧ poly r 128 + odds 128 ≤ level l * odds 128 * 1.253314 * expLo (r ^ 2 / 2) ∧
      level l * odds 128 * 1.2533143 * expHi (s ^ 2 / 2) < poly s 128 := by decide +kernel

theorem ends' : Ends := fun l hl => by
  obtain ⟨a, b, c, d, e⟩ := checked l hl
  have le : ((ends l - 1) / 2 ^ 12 : ℚ) ≤ ends l / 2 ^ 12 := by gcongr; linarith
  have h1 := edge_le (n := 257) (by norm_num) (Rat.cast_nonneg.2 (zero_le_two.trans (a.trans le)))
    ((tail_le (a.trans le) c d).trans_eq (level_cast l))
  have h2 := lt_edge (n := 257) (by norm_num) ((level_cast l).symm.trans_lt (lt_tail a (le.trans b) c e))
  push_cast at h1 h2
  rw [Int.ceil_eq_iff, reach]
  push_cast
  constructor <;> linarith

theorem eight_lt : 8 < reach 257 0 := by
  have := Int.ceil_eq_iff.1 (ends' 0 (by norm_num))
  norm_num [ends] at this; linarith [this.1]

theorem reach_le (l : ℕ) : reach 257 l ≤ 24.018 := by
  have := Int.ceil_eq_iff.1 (ends' 15 (by norm_num))
  have m : reach 257 l ≤ reach 257 15 := edge_le (by norm_num) (reach_nonneg (by norm_num) _) (by
    rw [reach, (edge_spec (by norm_num) _).2, chance_of_le le_rfl]
    nlinarith [(chance_mem (l + 1)).1, cut_mem.2])
  norm_num [ends] at this; linarith [this.2]

theorem below_eight : (chiLaw 257).real (Set.Ioc 0 8) ≤ 2⁻¹ ^ 114 := by
  have b : ∀ x ∈ Set.Icc (0 : ℝ) 8, chiDensity 257 x ≤ 8 ^ 256 * exp (-32) := fun x hx => by
    have a : (x / 8) ^ 256 ≤ exp (x / 8 - 1) ^ 256 :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [add_one_le_exp (x / 8 - 1)]) _
    rw [← exp_nat_mul] at a
    rw [chiDensity, show x ^ (257 - 1) = 8 ^ 256 * (x / 8) ^ 256 by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)], mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_) (by positivity)
    rw [← exp_add]; exact exp_le_exp.2 (by push_cast; nlinarith [hx.1, hx.2])
  have i := intervalIntegral.integral_mono_on (μ := volume) (by norm_num) ((continuous_chiDensity 257).intervalIntegrable 0 8)
    intervalIntegrable_const b
  have c := (Rat.cast_le (K := ℝ)).2 (show (8 : ℚ) * 8 ^ 256 ≤ 2⁻¹ ^ 114 * odds 128 * 1.253314 * expLo 32 by decide +kernel)
  have e := expLo_le (x := 32) (by norm_num)
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
    Rat.cast_ofNat, Rat.cast_ofScientific] at c
  rw [Rat.cast_ofNat] at e
  rw [chi_Ioc (by norm_num) le_rfl (by norm_num), div_le_iff₀ (chiTotal_pos (by norm_num)), chiTotal_eq]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at i
  have k : 8 * 8 ^ 256 ≤ 2⁻¹ ^ 114 * (odds 128 * √(π / 2)) * exp 32 :=
    c.trans (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root_mem.1 (by positivity)) (exp_pos _).le))
  refine i.trans ((mul_le_mul_of_nonneg_right k (exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem within'_succ (l : ℕ) : within' 257 (l + 1) = within 257 (l + 1) := by
  rw [within', max_eq_right (eight_lt.le.trans (edge_mono (by norm_num) (Nat.le_add_left 1 l))), within]

theorem within_prob {n l : ℕ} (hn : 0 < n) (h : l < 16) : IsProbabilityMeasure (within n l) := by
  haveI := chiLaw_prob hn
  refine cond_isProbabilityMeasure ?_
  rw [reach, chi_edges hn l.le_succ]
  simpa using mul_pos (sub_pos.2 cut_mem.2) (sub_pos.2 (chance_lt h))

theorem within'_zero : IsProbabilityMeasure (within' 257 0) ∧
    within' 257 0 ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 110) • within 257 0 := by
  haveI := chiLaw_prob (n := 257) (by norm_num)
  have z := edge_zero (n := 257) (by norm_num)
  have m := chi_edges (n := 257) (by norm_num) (Nat.zero_le 1)
  have c1 : chance 1 = 3 / 4 := by norm_num [chance, start, ranks]
  rw [z, chance_zero, c1] at m
  have s : (chiLaw 257).real (Set.Ioc 0 8) + (chiLaw 257).real (Set.Ioc 8 (reach 257 0)) = (1 - cut) * (1 - 3 / 4) := by
    rw [← measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) eight_lt.le, measureReal_def, reach, m,
      ENNReal.toReal_ofReal (by nlinarith [cut_mem.2])]
  have b := below_eight
  have cu : cut ≤ 1 / 100 := by unfold cut; norm_num
  set a := (chiLaw 257).real (Set.Ioc 8 (reach 257 0)) with ha
  have small : (2⁻¹ : ℝ) ^ 114 ≤ 1 / 100 := by norm_num
  have a0 : 0.23 ≤ a := by linarith
  have ea : chiLaw 257 (Set.Ioc 8 (reach 257 0)) = .ofReal a := (ofReal_measureReal).symm
  rw [within', z, max_eq_left (by norm_num)]
  refine ⟨cond_isProbabilityMeasure (by rw [ea]; simp; linarith), Measure.le_iff'.2 fun t => ?_⟩
  rw [within, z, ProbabilityTheory.cond, ProbabilityTheory.cond, ea, reach, m, smul_smul, Measure.smul_apply, Measure.smul_apply,
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by nlinarith), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (by norm_num)) le_rfl t)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by nlinarith), ← s]
  have : (2⁻¹ : ℝ) ^ 114 ≤ 2⁻¹ ^ 110 * 0.23 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left a0 (show (0 : ℝ) ≤ 2⁻¹ ^ 110 by positivity)]

theorem within'_prob : ∀ l < 16, IsProbabilityMeasure (within' 257 l)
  | 0, _ => within'_zero.1
  | l + 1, h => within'_succ l ▸ within_prob (by norm_num) h

theorem within'_le : ∀ l, within' 257 l ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 110) • within 257 l
  | 0 => within'_zero.2
  | l + 1 => Measure.le_iff'.2 fun t => by
    rw [within'_succ, Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (by positivity)))

theorem latent'_eq (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) (σ : ℤ) : latent' 257 O σ =
    ∑ l ∈ range 16, ENNReal.ofReal (chance l - chance (l + 1)) • spread O (within' 257 l) :=
  bind_shell (fun l => spread O (within' 257 l)) σ

theorem latentFloor : LatentFloor := by
  refine ⟨within'_prob, fun O σ => ⟨⟨?_⟩, ?_⟩⟩
  · rw [latent'_eq, Measure.finset_sum_apply, sum_congr rfl fun l hl => show _ = ENNReal.ofReal (chance l - chance (l + 1)) by
      haveI := within'_prob l (mem_range.1 hl); haveI := spread_prob (by norm_num) O (within' 257 l)
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one],
      ← ENNReal.ofReal_sum_of_nonneg fun l _ => sub_nonneg.2 (chance_anti l.le_succ), sum_range_sub', chance_zero,
      chance_of_le le_rfl, sub_zero, ENNReal.ofReal_one]
  · have h := (latentDensity 257 O σ (by norm_num)).2.2
    rw [latent_eq (by norm_num), ← sum_within (by norm_num), ← spread_sum (by norm_num)] at h
    refine Measure.le_iff'.2 fun t => ?_
    rw [mul_comm, ENNReal.ofReal_mul (by positivity), mul_smul, Measure.smul_apply, latent'_eq]
    refine le_trans ?_ (mul_le_mul_right (h t) _)
    simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, mul_sum]
    exact sum_le_sum fun l _ => (mul_le_mul_right (spread_le (by norm_num) O (within'_le l) t) _).trans_eq (mul_left_comm ..)

end Pingo.Scores.Proof
