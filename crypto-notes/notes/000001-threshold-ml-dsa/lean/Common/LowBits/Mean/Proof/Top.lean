import Common.LowBits.Mean.Statement
import Common.LowBits.Proof.Fresh
import Common.LowBits.Proof.Typical
import Common.Threshold.Proof.Average
/-! # Many probes under a random table, and Markov's inequality -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits.Mean
open Classical Finset Regularity MeasureTheory
open Common.Threshold.Witness (measurable_fixed lazy_eq_lintegral)
open scoped BigOperators ENNReal
variable {α Ω : Type} [MeasurableSpace Ω]

theorem mean_support (p : PMF α) (g : α → ℝ≥0∞) : mean p g = ∑' b : p.support, p b * g b :=
  (tsum_subtype_eq_of_support_subset (f := fun b => p b * g b) fun b hb => (PMF.mem_support_iff _ _).mpr
    fun e => hb (by simp [e])).symm
theorem measurable_mean (p : PMF α) {f : Ω → α → ℝ≥0∞} (h : ∀ a, Measurable (f · a)) : Measurable fun ω => mean p (f ω) := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  exact Measurable.ennreal_tsum fun b => (h b).const_mul _
theorem lintegral_mean (μ : Measure Ω) (p : PMF α) {f : Ω → α → ℝ≥0∞} (h : ∀ a, Measurable (f · a)) :
    ∫⁻ ω, mean p (f ω) ∂μ = mean p fun a => ∫⁻ ω, f ω a ∂μ := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  rw [lintegral_tsum fun b : p.support => ((h b).const_mul (p b)).aemeasurable]
  exact tsum_congr fun b => lintegral_const_mul _ (h b)
theorem mean_seed (g : Mat → ℝ≥0∞) (rho : Rho) : mean (unif (Rho → Mat)) (fun E => g (E rho)) = mean (unif Mat) g := by
  refine (Common.mean_unif_congr (Equiv.funSplitAt rho Mat) fun x => g x.1).trans ?_
  rw [Common.mean_unif_prod]
  exact congrArg _ (funext fun A => mean_const _ (g A))

variable (pre : Bytes) (L : ℕ)
/-- The key is atypical under the hash. -/
def Bad (H : Bytes → Out) (a : Rho × Mat) (k : Pair) : Prop := 1 / 2 < failAt H pre L a k ∨ 1 < L * 2 ^ 27 * fine a.2
theorem share_mean (H : Bytes → Out) : ENNReal.ofReal (share pre L H) =
    mean (unif Rho) fun rho => mean (unif Mat) fun A => mean Stock.key fun k => oneIf (Bad pre L H (rho, A) k) := by
  have e (E : Rho → Mat) : ENNReal.ofReal (atypical (.plain H E) pre Stock.key L) =
      mean (unif Rho) fun rho => mean Stock.key fun k => oneIf (Bad pre L H (rho, E rho) k) := by
    refine (share_eq (settlesPlain H E) Stock.key fun a s =>
      1 / 2 < failKey (.plain H E) pre L a s ∨ 1 < L * 2 ^ 27 * fine a.2).trans ?_
    simp only [mean_map, failKey_plain, Bad]
  rw [share, ← mean_unif_ofReal (g := fun E => atypical (.plain H E) pre Stock.key L) fun _ => ENNReal.toReal_nonneg]
  simp only [e]
  rw [mean_comm]
  exact congrArg _ (funext fun rho => mean_seed (fun A => mean Stock.key fun k => oneIf (Bad pre L H (rho, A) k)) rho)
/-- All of m probes fail. -/
def allFail (m : ℕ) (a : Rho × Mat) (k : Pair) : Prog Bytes (fun _ => Out) Prop :=
  (fun v => ∀ i, ∀ x ∈ (v i).1, x.c = 0) <$> each m fun _ => probeAt (call (R := fun _ => Out)) pre L a k
theorem fixed_allFail (m : ℕ) (H : Bytes → Out) (a k) : fixed H (allFail pre L m a k) True = .ofReal (failAt H pre L a k) ^ m := by
  rw [failAt, ← mean_oneIf, ← mean_each_all, ← fixed_probeAt, each_map, mean_map, ← fixed_each, allFail, fixed_map, apply_true,
    mean_map]
theorem measurable_bad (a k) : Measurable fun H => oneIf (Bad pre L H a k) := by
  have f : Measurable fun H => failAt H pre L a k := by
    have := (measurable_fixed (allFail pre L 1 a k) True).ennreal_toReal
    simpa only [fixed_allFail, pow_one, failAt, ENNReal.toReal_ofReal (chance_nonneg _ _)] using this
  exact Measurable.ite ((measurableSet_lt measurable_const f).union (MeasurableSet.const _)) measurable_const measurable_const
instance : IsProbabilityMeasure tables := by unfold tables; infer_instance
theorem lintegral_allFail (m : ℕ) (a k) : ∫⁻ H, fixed H (allFail pre L m a k) True ∂tables =
    val World.rom.env.answer (each m fun _ => probeAt World.rom.hash pre L a k) (fun _ => none)
      fun v => oneIf (∀ i, ∀ x ∈ (v i).1, x.c = 0) := by
  refine (lazy_eq_lintegral (fun _ : Bytes => unif Out) (allFail pre L m a k) True fun _ => none).symm.trans ?_
  rw [← Env.law_random, apply_true, Env.law, mean_bind]
  refine (mean_pure ..).trans ?_
  rw [mean_map]
  exact val_map _ _ _ oneIf

variable {L} (lo : 814 ≤ L) (hi : L ≤ 2 ^ 64)
include lo hi
theorem key_le (moment : BallMoment) (zero : BallZero) (fixedC : FixedChallenge) (a : Rho × Mat) {k : Pair} (hk : ShortKey k) :
    ∫⁻ H, oneIf (Bad pre L H a k) ∂tables ≤
      oneIf (¬ Light (low (image a.2 k))) + (oneIf (¬ fine a.2 ≤ 1 / 2 ^ 190) + .ofReal (1 / 2 ^ 205)) := by
  have one : ∫⁻ H, oneIf (Bad pre L H a k) ∂tables ≤ 1 := (lintegral_mono fun _ => oneIf_le_one _).trans (by simp)
  by_cases light : Light (low (image a.2 k)); swap
  · exact one.trans (le_trans (if_pos light).ge le_self_add)
  by_cases hA : fine a.2 ≤ 1 / 2 ^ 190; swap
  · exact one.trans (le_trans (if_pos hA).ge (le_self_add.trans le_add_self))
  refine le_trans ?_ (le_add_self.trans le_add_self)
  have regular : L * 2 ^ 27 * fine a.2 ≤ 1 := by
    have : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
    calc _ ≤ 2 ^ 64 * 2 ^ 27 * (1 / 2 ^ 190 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hA (Main.meanFine.1 a.2) (by positivity)
      _ ≤ 1 := by norm_num
  have markov (m : ℕ) (H) : oneIf (Bad pre L H a k) ≤ 2 ^ m * fixed H (allFail pre L m a k) True := by
    unfold oneIf
    split_ifs with b
    · rw [fixed_allFail, ← mul_pow]
      refine one_le_pow₀ ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
      have := b.resolve_right (not_lt.2 regular)
      linarith
    · exact zero_le
  have all (m : ℕ) (hm : 0 + m * (2 * L + 3) ≤ 2 ^ 80) : ∫⁻ H, oneIf (Bad pre L H a k) ∂tables ≤ 2 ^ m * .ofReal 0.443 ^ m := by
    refine (lintegral_mono (markov m)).trans ?_
    rw [lintegral_const_mul _ (measurable_fixed _ _), lintegral_allFail]
    exact mul_le_mul_right (probes_fail lazyRom moment zero fixedC hk light hA pre lo hi m
      (n := 0) ⟨∅, le_rfl, fun x o h => by cases h⟩ hm) _
  exact (all 1200 (table_le hi)).trans power_le
theorem small_of (keys : MostKeysLight) (moment : BallMoment) (zero : BallZero) (fixedC : FixedChallenge) :
    Measurable (share pre L) ∧ ∫⁻ H, .ofReal (share pre L H) ∂tables ≤ .ofReal (1 / 2 ^ 203) := by
  have m₁ (rho A) := measurable_mean Stock.key fun k => measurable_bad pre L (rho, A) k
  have m₂ (rho) := measurable_mean (unif Mat) fun A => m₁ rho A
  refine ⟨?_, ?_⟩
  · have := (measurable_mean (unif Rho) m₂).ennreal_toReal
    have h0 (H) : 0 ≤ share pre L H := expect_nonneg fun _ _ => ENNReal.toReal_nonneg
    simpa only [← share_mean, ENNReal.toReal_ofReal (h0 _)] using this
  simp only [share_mean]
  rw [lintegral_mean _ _ m₂]
  refine mean_le fun rho _ => ?_
  rw [lintegral_mean _ _ (m₁ rho)]
  have each (A : Mat) : ∫⁻ H, mean Stock.key (fun k => oneIf (Bad pre L H (rho, A) k)) ∂tables ≤
      mean Stock.key (fun k => oneIf (¬ Light (low (image A k)))) + (oneIf (¬ fine A ≤ 1 / 2 ^ 190) + .ofReal (1 / 2 ^ 205)) := by
    rw [lintegral_mean _ _ fun k => measurable_bad pre L (rho, A) k, ← mean_const Stock.key (oneIf _ + _), ← mean_add]
    exact mean_mono_on fun k hk => key_le pre lo hi moment zero fixedC (rho, A) (short_key k hk)
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ Light (low (image A k)))) ≤ .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal keys)
    rw [← mean_oneIf, mean_bind]
    exact congrArg _ (funext fun A => (mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ Light t)).symm)
  refine (mean_mono each).trans ?_
  rw [mean_add, mean_add, mean_const]
  refine (add_le_add heavy (add_le_add irregular_le le_rfl)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
omit lo hi in
theorem closes_of (small : Small) : Closes := fun pre L n f g c lo hi hc h => by
  obtain ⟨m, b⟩ := small pre L lo hi
  have m' : Measurable fun H => (n : ℝ≥0∞) * .ofReal (share pre L H) := m.ennreal_ofReal.const_mul _
  refine (lintegral_mono (g := fun H => .ofReal (g H) + (n * .ofReal (share pre L H) + .ofReal c)) fun H => ?_).trans ?_
  · refine (ENNReal.ofReal_le_ofReal ((h H).trans_eq (add_assoc ..))).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl (ENNReal.ofReal_add_le.trans_eq ?_)))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [lintegral_add_right _ (m'.add_const _), lintegral_add_right _ measurable_const,
    lintegral_const_mul _ m.ennreal_ofReal, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_add (by positivity) hc,
    div_eq_mul_one_div, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  gcongr
end Common.LowBits.Mean
