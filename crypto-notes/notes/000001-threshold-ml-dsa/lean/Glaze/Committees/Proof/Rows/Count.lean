import Glaze.Committees.Statement.Rows
import Ogive.Proof.Integers.Scored
import Ogive.Proof.Integers.Mixture
import Ogive.Proof.Integers.Drawn
import Ogive.Proof.Integers.Noise
/-! # Lemma 4: the count of a program that errs by at most 2^7 units -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Gauss Real MeasureTheory
open Set hiding unit
open Ogive hiding noise
open Ogive.Ints hiding noiseLaw mixture
open Ogive.Ints.Mix hiding fine_ratio rounded_eq
open Ogive.Ints.Score hiding first_pad given_noise drawn some_noise given_close rounded_eq
open scoped ENNReal
open Rime (Strings gaussianSample)
open Rime.Lemmas.Sampler (blk PV)
open Rime.Constants (void samp_none samp_some)
set_option maxRecDepth 4000

theorem fine_ratio {σ w : ℝ} (hσ : 2 ^ 56 ≤ σ) (w0 : 0 ≤ w) (w1 : w ≤ 37) {D : ℝ → ℝ} {N : ℕ} [NeZero N] (hD : ContinuousOn D (Icc 0 1))
    (mD : Measurable D) (slow : Slow D N) (C : ℝ) : RatioLe (.ofReal (1 + 1 / 2 ^ 100))
      (do let k ← unif (Fin N); let j ← gauss σ; gauss σ (C - w * j + (mid D N k - 1 / 2))) (fine mD C (σ * √(1 + w ^ 2))) := fun n => by
  have hN := NeZero.pos N
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have s0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  have r1 : 1 ≤ √(1 + w ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have r2 : √(1 + w ^ 2) ≤ 38 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  set B := σ * √(1 + w ^ 2) with hB
  have B1 : 2 ^ 56 ≤ B := by nlinarith
  have B0 : 0 < B := lt_of_lt_of_le (by norm_num) B1
  have e : B ^ 2 = (-w) ^ 2 * σ ^ 2 + σ ^ 2 := by rw [hB, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h' : 1.99 ≤ σ * σ / B := by rw [le_div_iff₀ B0, hB]; nlinarith
  have c : 1 - 1 / 2 ^ 111 ≤ 1 - 1 / (2 * B ^ 2) := by
    have : (2 : ℝ) ^ 111 ≤ 2 * B ^ 2 := by nlinarith
    gcongr
  have num : (1 + 1 / 2 ^ 111) / (1 - 1 / 2 ^ 111) ^ 2 ≤ (1 + 1 / 2 ^ 100) * (1 - 1 / (2 * B ^ 2)) ^ 2 :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c 2) (by norm_num))
  rw [fine, Measure.toPMF_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton n)]
  refine le_trans ?_ (mul_le_mul_right (fine_mass (le_trans (by norm_num) B1) hN hD mD slow C n) _)
  rw [← mean_ind_eq]
  simp only [mean_bind']
  simp only [mean_ind_eq]
  have step (k : ℕ) := inner (le_trans (by norm_num) hσ) B0 e h' (fun j => C - w * j + (mid D N k - 1 / 2))
    (-(C - n - 1 / 2 + mid D N k)) n fun j => by ring
  refine (mean_mono _ fun (k : Fin N) _ => step k).trans ?_
  have pos (x : ℝ) : 0 ≤ rho B x / (B * √(2 * π)) := (div_pos (rho_pos _ _) (by positivity)).le
  rw [mean_unif, Fintype.card_fin, ← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by norm_num) (pos _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos p, ← ENNReal.ofReal_mul (by norm_num), Finset.sum_range, Finset.mul_sum,
    Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
  rw [rho_neg]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right num (pos _)) p.le).trans (le_of_eq ?_)
  ring

theorem mixture : ∃ d : ℕ → ℝ, (∀ k < 2 ^ 64, |d k - 2 ^ 60 * dither 5 (k / 2 ^ 64)| ≤ 1) ∧ ∀ C w : ℝ, 0 ≤ w → w ≤ 37 → RatioLe (.ofReal (1 + 1 / 2 ^ 100))
    (do let k ← unif (Fin (2 ^ 64)); let j ← gauss ς; let n ← gauss ς (C - w * j + d k); pure (n >>> (60 : ℕ)))
    (rounded 5 (C / 2 ^ 60) (ς * √(1 + w ^ 2) / 2 ^ 60)) := by
  refine ⟨fun k => mid (scaled 5) (2 ^ 64) k - 1 / 2, fun k hk => ?_, fun C w w0 w1 => ?_⟩
  · have := mid_near (by positivity) (continuous_scaled (g := 5) (by norm_num)) (slow_scaled (by norm_num) (by norm_num)) hk (left_mem_Icc.2 (cell_le _ k))
    rw [Nat.cast_pow, Nat.cast_ofNat, scaled, abs_le] at this
    exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  · have := (fine_ratio le_ς w0 w1 (continuous_scaled (g := 5) (by norm_num)) (measurable_scaled 5) (slow_scaled (by norm_num) (by norm_num)) C).map
      fun n : ℤ => n >>> (65 - 5 : ℕ)
    rw [← Mix.rounded_eq] at this
    convert this using 1
    exact ext_mean fun φ => by simp only [mean_map, mean_bind', mean_pure']
/-- The first pad value, against a Gaussian whose centre lies within 129. -/
theorem first_pad (t : ℤ) (c : ℝ) (h : |t - c| ≤ 129) :
    renyi (2 ^ 14) ((padOf (lane padTable)).map (t - ·)) (gauss ς c) ≤ .ofReal (exp ((2 ^ 14 - 1) * (8.05 * unit + 0.51 / 2 ^ 86))) := by
  have s0 := ς_pos
  have e : (gauss ς).map (t - ·) = gauss ς t := by
    have := gauss_map_add s0.ne' (-0) t
    rw [← gauss_map_neg s0.ne', PMF.map_comp, neg_zero, zero_add] at this
    exact (congrArg (PMF.map · _) (funext fun x => by simp only [comp_apply]; ring)).trans this
  have one := (renyi_map (by norm_num) _ _ (t - ·)).trans (pad_order (a := 2 ^ 15) (by norm_num) padOrder)
  have two : renyi (2 ^ 15 - 1) (gauss ς t) (gauss ς c) ≤ .ofReal (exp (1 / 2 ^ 110 * (2 ^ 15 - 1) + (2 ^ 15 - 1) * (2 ^ 15 - 2) * 8321 / 2 ^ 115)) := by
    refine (renyi_gauss_le (α := 2) (by norm_num) (abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le).2 (by norm_num) _ _).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have d0 := delta_nonneg 2
    have d1 := delta_lt_one (a := 2) (by norm_num)
    rw [exp_add, exp_mul]
    refine mul_le_mul (rpow_le_rpow (div_nonneg (by linarith) (by linarith)) (band_two.trans (by linarith [add_one_le_exp (1 / 2 ^ 110 : ℝ)])) (by norm_num))
      (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
    have : (t - c) ^ 2 ≤ 16641 := by nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
    rw [ς_sq, div_le_iff₀ (by norm_num)]
    nlinarith
  refine (triangle _ _ (gauss ς t) _ _ (by norm_num)).trans ?_
  rw [show (2 * 2 ^ 14 : ℝ) = 2 ^ 15 by norm_num]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (e ▸ one) (by norm_num)) (ENNReal.rpow_le_rpow two (by norm_num))).trans ?_
  rw [exp_rpow, exp_rpow, exp_mul_exp]
  exact exp_mono (by linarith [unit_pos])
theorem count_near {C w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 37) (T : ℤ → ℕ → ℤ) (hT : ∀ j k, |T j k - (C - w * j + 2 ^ 60 * dither 5 (k / 2 ^ 64))| ≤ 2 ^ 7) :
    renyi (2 ^ 14) ((fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ)) <$> freeNoise) (rounded 5 (C / 2 ^ 60) (ς * √(1 + w ^ 2) / 2 ^ 60)) ≤
      .ofReal (exp ((2 ^ 14 - 1) * (8 * unit + 1 / 2 ^ 86 + 1 / 2 ^ 90))) := by
  obtain ⟨d, hd, hm⟩ := mixture
  have u0 := unit_pos
  have u1 := Score.unit_le
  have ha : (1 : ℝ) < 2 ^ 14 := by norm_num
  have shape : (fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ)) <$> freeNoise = (unif (Fin (2 ^ 64))).bind fun k =>
      (padOf (lane padTable)).bind fun j => ((padOf (lane padTable)).map (T j k - ·)).map fun n : ℤ => n >>> (60 : ℕ) := ext_mean fun φ => by
    simp only [freeNoise, mean_map', mean_bind', mean_pure', mean_bind, mean_map]
  rw [shape]
  refine (ratio_after ha (renyi_bind_right ha _ fun k _ => (renyi_bind_le_mul ha _ _ fun j _ => (renyi_map ha ..).trans (first_pad _ _ ?_)).trans
    ((mul_le_mul_left (pad_order ha lane_order) _).trans_eq (exp_mul_exp ..))) (hm C w w0 w1)).trans (exp_mono (by linarith))
  have h1 := abs_le.1 (hT j k)
  have h2 := abs_le.1 (hd k k.2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The noise from one call of Sample -/
def noiseLaw : PMF (Option Noise) := uncurry noise <$> unif _
theorem pad_bits : Rime.Lemmas.Sampler.strBits (blk (2 ^ 31) 1) (blk 1 1) ≤ 5440 := by decide +kernel
theorem noise_none : noiseLaw none ≤ .ofReal void := by
  rw [← mean_ind_eq, noiseLaw, mean_map', mean_unif_prod]
  refine le_of_eq_of_le ?_ (samp_none (v₁ := (2 ^ 31, 1)) (v₂ := (1, 1)) pad_bits)
  rw [← mean_ind_eq, mean_map]
  simp only [uncurry, noise, Option.map_eq_none_iff, mean_const]
/-- Eight places among independent values. -/
theorem eight {S : Type} [Fintype S] [Nonempty S] (f : S → ℤ) (ψ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ≥0∞) :
    mean (each (5 * 256) fun _ => (unif S).map f) (fun s => ψ (fun i => s ⟨i, by omega⟩) fun i => s ⟨i + 4, by omega⟩) =
      mean (each 4 fun _ => (unif S).map f) fun y => mean (each 4 fun _ => (unif S).map f) fun x => ψ x y := by
  let e : Fin 4 ⊕ Fin 4 → Fin (5 * 256) := Sum.elim (fun i => ⟨i + 4, by omega⟩) fun i => ⟨i, by omega⟩
  have he : Injective e := by
    rintro (i | i) (j | j) h <;> have := congrArg Fin.val h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at this
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext this)
  simp only [Ladder.each_map, mean_map, ← unif_pi]
  rw [← mean_unif_prod fun z : (Fin 4 → S) × (Fin 4 → S) => ψ (fun i => f (z.2 i)) fun i => f (z.1 i), ← mean_unif_congr (Equiv.sumArrowEquivProdArrow ..),
    ← Rime.Constants.unif_restrict he, mean_map]
  rfl
theorem noise_some (ξ : Noise) : noiseLaw (some ξ) ≤ freeNoise ξ := by
  rw [← mean_ind_eq, ← mean_ind_eq, noiseLaw, mean_map', mean_unif_prod, mean_comm, freeNoise, ← unif_word]
  simp only [mean_bind', mean_pure', mean_map, padOf, mean_map']
  refine mean_mono _ fun d _ => ?_
  let φ (x : Pair) : ℝ≥0∞ := ind ((joined fun i => x.1 ⟨i, by omega⟩, joined fun i => x.1 ⟨i + 4, by omega⟩, Rime.le d) = ξ)
  refine le_of_le_of_eq ?_ (eight _ fun x y => ind ((joined x, joined y, Rime.le d) = ξ))
  calc _ = mean ((unif Strings).map (gaussianSample (2 ^ 31, 1) (1, 1))) (·.elim 0 φ) := by
        rw [mean_map]
        refine mean_congr _ fun X _ => ?_
        simp only [uncurry, noise]
        cases gaussianSample (2 ^ 31, 1) (1, 1) X
        · simp
        · simp only [Option.map_some, Option.some.injEq, Option.elim]; rfl
    _ ≤ mean (indep₂ (fun _ => lane padTable) fun _ => lane (blk 1 1)) φ := by
        rw [RimeCapped.mean_option, Option.elim, mul_zero, zero_add]
        refine ENNReal.tsum_le_tsum fun x => mul_le_mul_left ((samp_some (v₁ := (2 ^ 31, 1)) (v₂ := (1, 1)) pad_bits x).trans_eq ?_) _
        rw [indep₂_apply, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Rime.Lemmas.Sampler.Hop.PV_nonneg _ _),
          ENNReal.ofReal_prod_of_nonneg fun _ _ => Rime.Lemmas.Sampler.Hop.PV_nonneg _ _, ENNReal.ofReal_prod_of_nonneg fun _ _ => Rime.Lemmas.Sampler.Hop.PV_nonneg _ _]
        simp only [laneMass _ _]; rfl
    _ = _ := by simp only [indep₂, mean_bind', mean_pure', φ, mean_const]; rfl
theorem given_noise : noiseLaw.toOuterMeasure {x | x.isSome} ≠ 0 ∧ RatioLe (.ofReal (exp (3 / 2 ^ 121))) (given noiseLaw (·.isSome)) (freeNoise.map some) := by
  have low : .ofReal (exp (-(3 / 2 ^ 121))) ≤ noiseLaw.toOuterMeasure {x | x.isSome} := by
    have c := event_compl noiseLaw {x | x.isSome}
    rw [show {x : Option Noise | x.isSome}ᶜ = {none} by ext x; cases x <;> simp, PMF.toOuterMeasure_apply_singleton] at c
    refine (ENNReal.add_le_add_iff_right (noiseLaw.apply_ne_top none)).1 ((add_le_add_right noise_none _).trans (le_of_le_of_eq ?_ c.symm))
    rw [← ENNReal.ofReal_add (exp_pos _).le (by unfold void; positivity), ENNReal.ofReal_le_one, exp_neg, ← le_sub_iff_add_le,
      inv_le_comm₀ (exp_pos _) (by unfold void; norm_num)]
    exact le_trans (by unfold void; norm_num) (add_one_le_exp _)
  have z := ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le low).ne'
  refine ⟨z, fun x => ?_⟩
  cases x with
  | none => simp [given_apply z]
  | some ξ =>
    rw [← mean_ind_eq (freeNoise.map some), mean_map]
    simp only [Option.some.injEq, mean_ind_eq]
    refine (ratioLe_given_of_le low _).trans (mul_le_mul' ?_ (noise_some ξ))
    rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), exp_neg, inv_inv]
theorem some_noise : ∃ ξ, some ξ ∈ noiseLaw.support := by
  obtain ⟨x, s, m⟩ := event_ne_zero_iff.1 given_noise.1
  obtain ⟨ξ, rfl⟩ := Option.isSome_iff_exists.1 s
  exact ⟨ξ, m⟩
theorem given_close {C w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 37) (T : ℤ → ℕ → ℤ)
    (hT : ∀ ξ, (∃ b d, noise b d = some ξ) → |T ξ.2.1 ξ.2.2 - (C - w * ξ.2.1 + 2 ^ 60 * dither 5 (ξ.2.2 / 2 ^ 64))| ≤ 2 ^ 7) :
    Close errors.count ((·.elim 0 fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ)) <$> given noiseLaw (·.isSome))
      (rounded 5 (C / 2 ^ 60) (ς * √(1 + w ^ 2) / 2 ^ 60)) := by
  obtain ⟨T', near', same⟩ : ∃ T' : ℤ → ℕ → ℤ, (∀ j k, |T' j k - (C - w * j + 2 ^ 60 * dither 5 (k / 2 ^ 64))| ≤ 2 ^ 7) ∧
      ∀ ξ, (∃ b d, noise b d = some ξ) → T' ξ.2.1 ξ.2.2 = T ξ.2.1 ξ.2.2 := by
    refine ⟨fun j k => if ∃ i b d, noise b d = some (i, j, k) then T j k else round (C - w * j + 2 ^ 60 * dither 5 (k / 2 ^ 64)),
      fun j k => ?_, fun ξ h => if_pos ⟨ξ.1, h⟩⟩
    dsimp only
    split_ifs with h
    · exact h.elim fun i h => hT (i, j, k) h
    · rw [abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)
  have e : (·.elim 0 fun ξ : Noise => (T ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ)) <$> given noiseLaw (·.isSome) =
      (given noiseLaw (·.isSome)).map (·.elim 0 fun ξ => (T' ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ)) := ext_mean fun φ => by
    rw [mean_map', mean_map]
    refine mean_congr _ fun x hx => ?_
    cases x with
    | none => rfl
    | some ξ =>
      obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset hx)
      have e : noise z.1 z.2 = some ξ := by rwa [uncurry] at e
      simp only [Option.elim, same ξ ⟨z.1, z.2, e⟩]
  have u0 := unit_pos
  have ratio := given_noise.2.map (·.elim 0 fun ξ => (T' ξ.2.1 ξ.2.2 - ξ.1) >>> (60 : ℕ))
  rw [PMF.map_comp] at ratio
  have v : (1 : ℝ) / 2 ^ 119 ≤ 2 ^ (-118.1 : ℝ) := by
    rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine ⟨by unfold errors; positivity, e ▸ (ratio_before (by norm_num) ratio (count_near w0 w1 T' near')).trans (exp_mono ?_)⟩
  change _ ≤ _ * (8 * unit + _ + _ + _)
  linarith
end Glaze.Committees
