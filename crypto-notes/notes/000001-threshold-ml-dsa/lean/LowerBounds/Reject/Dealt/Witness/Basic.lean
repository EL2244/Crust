import LowerBounds.Reject.Dealt.Main
import LowerBounds.Reject.Gauss.Witness.Mldsa
/-! # A test that reads a hidden coin and shows a further value, and a control -/
noncomputable section
namespace LowerBounds.Reject.Dealt
open MeasureTheory ProbabilityTheory Real Set Function Common LowerBounds.Reject.Gauss
open scoped ENNReal

variable {T R n : ℕ} {D : Type}

/-- A uniform coin in `[0, 1)`. -/
def coin : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure coin := ⟨by simp [coin]⟩

/-- The corrupt parties see a standard normal value, as they would see a response on a joint coordinate, and not the
coin. -/
def sight (D : Type) : Sight D (ℝ × ℝ) ℝ where
  base _ := volume
  dens _ := gaussianPDFReal 0 1
  rest _ := (Kernel.const ℝ coin).prod Kernel.id

/-- The material is a coin and that value. The test is 0 or 1: it passes if the coin falls below the chance `M.acc`. -/
def tossed (M : Model T R n D) : Material D (Fin T → State R n) (ℝ × ℝ) where
  dist d := (volume.withDensity fun i => ENNReal.ofReal (gaussianPDFReal 0 1 i)).bind ((sight D).rest d)
  test d p := if p.2.1 < M.acc d p.1 then 1 else 0

theorem coin_below {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∫ t, (if t < a then (1 : ℝ) else 0) ∂coin = a := by
  have e : (fun t => if t < a then (1 : ℝ) else 0) = (Iio a).indicator 1 := by
    funext t; simp [indicator]
  have e2 : Iio a ∩ Ico 0 1 = Ico 0 a := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
  rw [e, integral_indicator_one measurableSet_Iio, coin, measureReal_def, Measure.restrict_apply measurableSet_Iio, e2,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h0]

variable {M : Model T R n D}

theorem tossed_ok (ht : M.TestOk) : (tossed M).Ok ∧ (sight D).Ok (tossed M) := by
  have hk : ∀ d, IsMarkovKernel ((sight D).rest d) := fun d => by unfold sight; infer_instance
  refine ⟨fun d => ⟨?_, ?_, fun p => ?_⟩, fun d => ⟨?_, measurable_gaussianPDFReal 0 1, hk d, rfl⟩⟩
  · have := hk d
    have e : (volume.withDensity fun i => ENNReal.ofReal (gaussianPDFReal 0 1 i)) = gaussianReal 0 1 :=
      (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm
    simp only [tossed, e]; infer_instance
  · exact Measurable.ite (measurableSet_lt measurable_snd.fst ((ht d).1.comp measurable_fst)) measurable_const
      measurable_const
  · simp only [tossed]; split_ifs <;> norm_num
  · unfold sight; infer_instance

theorem tossed_passes (ht : M.TestOk) (d : D) (i : ℝ) (x : Fin T → State R n) :
    (sight D).passes (tossed M) d i x = gaussianPDFReal 0 1 i * M.acc d x := by
  have hm : Measurable fun w : ℝ × ℝ => if w.1 < M.acc d x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const
  simp only [Sight.passes, sight, tossed, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac]
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable, coin_below ((ht d).2 x).1 ((ht d).2 x).2]

theorem lintegral_dens (a : ℝ≥0∞) (ha : a ≠ ⊤) : ∫⁻ i, ENNReal.ofReal (gaussianPDFReal 0 1 i) * a = a := by
  rw [lintegral_mul_const' _ _ ha, lintegral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]

theorem tossed_mean (ht : M.TestOk) : M.acc = (tossed M).mean := by
  funext d x
  have h := lintegral_passes (tossed_ok ht).1 (tossed_ok ht).2 d x
  simp only [tossed_passes ht, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)] at h
  rw [show (sight D).base d = volume from rfl, lintegral_dens _ ENNReal.ofReal_ne_top] at h
  exact (ENNReal.ofReal_eq_ofReal_iff ((ht d).2 x).1 (mean_nonneg (tossed_ok ht).1 d x)).1 h

/-- Each test with a key-free proof has a form that is 0 or 1, reads a hidden coin, shows one more value and meets all
premises. -/
theorem tossed_meets (ht : M.TestOk) {ε : ℝ} (hk : M.KeyFree ε) :
    Ok M (tossed M) (fun _ => sight D) ∧ KeyFree M (tossed M) (fun _ => sight D) ε := by
  have hok : Ok M (tossed M) fun _ => sight D := ⟨(tossed_ok ht).1, fun _ => (tossed_ok ht).2, tossed_mean ht⟩
  have hp := (averages T R n D _ _ M _ _ ε hok).2.1
  refine ⟨hok, fun j B hB hj => ?_⟩
  obtain ⟨G, hG, h⟩ := hk j B hB hj
  refine ⟨fun d p => gaussianPDFReal 0 1 p.1 * G d p.2,
    fun d => ((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul ((hG d).comp measurable_snd), ?_⟩
  rw [hp, hp]
  refine le_trans (mean_le_mean _ fun d => lintegral_mono fun x => lintegral_mono fun u => lintegral_mono fun z =>
    le_of_eq ?_) h
  simp only [tossed_passes ht, mul_left_comm (M.pieceDensity j _), hell_mul (gaussianPDFReal_nonneg 0 1 _),
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
  exact lintegral_dens _ ENNReal.ofReal_ne_top

/-- At nine parties in ML-DSA-65's setting, such a test passes between once in 250 and once in 66 attempts. -/
theorem nine_between (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : Model 9 11 256 D) (m : Material D (Fin 9 → State 11 256) (ℝ × ℝ)) (s : Fin 9 → Sight D (ℝ × ℝ) ℝ),
      Mldsa65 M ∧ Ok M m s ∧ KeyFree M m s (1 / 2 ^ 64) ∧ (∀ d p, m.test d p = 0 ∨ m.test d p = 1) ∧
      1 / ((250 : ℕ) : ℝ≥0∞) ≤ (pass M m fun _ => honest) ∧ (pass M m fun _ => honest) ≤ 1 / 66 := by
  obtain ⟨h1, h2, h3⟩ := (witness data c hc).1
  obtain ⟨hok, hk⟩ := tossed_meets h1.1 h2
  obtain ⟨-, hp, hf, -⟩ := averages _ _ _ D _ _ _ _ _ (1 / 2 ^ 64) hok
  refine ⟨_, _, _, h1, hok, hk, fun d p => ?_, by rw [hp]; exact h3, ?_⟩
  · simp only [tossed]; split_ifs <;> simp
  · rw [hp]; exact (attemptsMldsa65 D).1 _ h1 (hf hk)

/-- A control: the simulation must not get the key part. If it could read a copy of `u`, say from its sight, the
test that always passes would have no error, and it has no key-free proof. -/
theorem control_dependent (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Model 9 11 256 D, Mldsa65 M ∧ M.passHonest = 1 ∧ ¬M.KeyFree (1 / 2 ^ 64) ∧
      ∃ G : Fin 9 → D → Vec 11 256 → Vec 11 256 → ℝ, ∀ j d x u z, hell (M.passDensity j d x u z) (G j d u z) = 0 := by
  set M := equal65 9 data c 6.3 1.41 fun _ _ => 1
  have ht : M.TestOk := fun d => ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have h1 : Mldsa65 M := mldsa65_equal (by norm_num) hc ht
  have hp : M.passHonest = 1 := by
    refine le_antisymm (Model.pass_le_one ht M.allowed_honest) (Model.le_mean fun d => ?_)
    simp [Model.playDist_honest, show M.acc d = fun _ => 1 from rfl]
  refine ⟨M, h1, hp, fun hk => ?_, fun j d u z => M.pieceDensity j (z - M.mul d u), fun j d x u z => ?_⟩
  · have := (attemptsMldsa65 D).1 M h1 hk
    rw [hp] at this
    exact absurd this (by norm_num)
  · simp [Model.passDensity, hell, show M.acc d = fun _ => 1 from rfl]

end LowerBounds.Reject.Dealt
