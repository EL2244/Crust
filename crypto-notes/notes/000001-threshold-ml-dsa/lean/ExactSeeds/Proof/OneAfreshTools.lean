import ExactSeeds.Proof.OnePlan
/-! # Three facts on a uniform low part

A value may be drawn again given its high bits. The leak of the low part has one distribution for all shifts. Where all
marks are 0, a low part that is drawn afresh among the passing values has at least `1 - δ` times the true mass. -/
noncomputable section
namespace ExactSeeds.Proof.One.After
open Classical Finset Common Online
open scoped BigOperators ENNReal

/-- A value may be drawn again among those with the same image. -/
theorem resample {β γ : Type} (p : PMF β) (f : β → γ) (F : γ → β → ℝ≥0∞) :
    mean p (fun x => F (f x) x) = mean p fun x => mean (given p fun x' => f x' = f x) (F (f x)) := by
  rw [← mean_map p f fun v => mean (given p fun x' => f x' = v) (F v)]
  have e (v : γ) : p.map f v * mean (given p fun x' => f x' = v) (F v) =
      mean p fun x => if f x = v then F v x else 0 := by
    have := mul_mean_given p (fun x' => f x' = v) (F v)
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean.eq_1 (p.map f), tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => if_neg hv.symm, if_pos rfl]

/-- A mean over the middle draw, with the low part outside. -/
theorem mean_middle (F : Draw → ℝ≥0∞) :
    mean middleDraw F = mean (unif (Vec 6 Fq)) fun w => mean (nonce 5) fun y => F (y, w) := by
  rw [mean_comm]
  simp only [middleDraw, mean_bind', mean_pure']

/-- The high bits with the leak of the low part have one distribution for all shifts. -/
theorem low_leak (h : MiddleLeaks) (e : Tops → Vec 6 ℤ) (F : Tops → Leak 6 → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => F (tops w) (leakW w (e (tops w)))) =
      mean (unif (Vec 6 Fq)) fun w => F (tops w) (leakW w 0) := by
  have := congrArg (fun p => mean p fun v : Tops × Leak 6 × Leak 5 => F v.1 v.2.1) (h e 0)
  simpa only [mean_map', mean_middle, mean_const] using this

/-- The leak under a lie may be drawn afresh in the cells of the high bits. -/
theorem low_afresh (h : MiddleLeaks) (e : Tops → Vec 6 ℤ) (F : Tops → Leak 6 → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => F (tops w) (leakW w (e (tops w)))) =
      mean (unif (Vec 6 Fq)) fun w =>
        mean (given (unif (Vec 6 Fq)) fun w' => tops w' = tops w) fun w' => F (tops w) (leakW w' 0) := by
  rw [low_leak h]
  exact resample _ tops fun a w => F a (leakW w 0)

theorem rate_nonneg {n : ℕ} (σ : Sorting n) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : 0 ≤ σ.rate r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg r0 _) (pow_nonneg (sub_nonneg.2 r1) _)

theorem delta_nonneg (σ : Slots) : 0 ≤ σ.delta :=
  add_nonneg (add_nonneg (rate_nonneg _ (by norm_num) (by norm_num)) (rate_nonneg _ (by norm_num) (by norm_num)))
    (rate_nonneg _ (by norm_num) (by norm_num))

theorem low_rate_le (σ : Slots) : σ.low.rate (631 / 523383) ≤ σ.delta := by
  have a := rate_nonneg σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have b := rate_nonneg σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  unfold Slots.delta
  linarith

/-- Where all marks of the low part are 0, a fresh passing value has at least `1 - δ` times the mass of the true one. -/
theorem ratio (hb : LowBox) (ho : LowOver) (σ : Slots) (e : Tops → Vec 6 ℤ) (he : ∀ a k, |e a k| ≤ 196)
    (F : Tops → Vec 6 ℤ → ℝ≥0∞) (hF : ∀ a u, F a u ≤ 1) :
    .ofReal (1 - σ.delta) * mean (unif (Vec 6 Fq))
        (fun w => ind (σ.low.Clear (leakW w (e (tops w)))) * F (tops w) (lowPart w (e (tops w)))) ≤
      mean (unif (Vec 6 Fq)) fun w => ind (σ.low.Clear (leakW w (e (tops w)))) *
        mean (boxInt 6 197 523382) (F (tops w)) := by
  have h1 := hb e F he
  have h2 := hb e (fun a _ => mean (boxInt 6 197 523382) (F a)) he
  have h3 := ho σ.low e (fun a => mean (boxInt 6 197 523382) (F a)) he
  simp only [mean_const] at h2
  have fin : mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w (e (tops w)))) *
      mean (boxInt 6 197 523382) (F (tops w))) ≠ ⊤ :=
    mean_ne_top _ fun w => mul_le_one' (ind_le_one _) (mean_le_one _ (hF _))
  have split : mean (unif (Vec 6 Fq)) (fun w => ind (σ.low.Clear (leakW w (e (tops w)))) *
        mean (boxInt 6 197 523382) (F (tops w))) +
      mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w (e (tops w))) ∧ σ.low.Over (near (leakW w (e (tops w))))) *
        mean (boxInt 6 197 523382) (F (tops w))) =
      mean (unif (Vec 6 Fq)) fun w => ind (AllPass (leakW w (e (tops w)))) * mean (boxInt 6 197 523382) (F (tops w)) := by
    rw [← mean_add]
    refine mean_congr _ fun w _ => ?_
    rw [← add_mul]
    congr 1
    by_cases a : AllPass (leakW w (e (tops w)))
    · by_cases o : σ.low.Over (near (leakW w (e (tops w))))
      · rw [ind_neg fun c : σ.low.Clear _ => c.1 o, ind_pos ⟨a, o⟩, ind_pos a, zero_add]
      · rw [ind_pos (show σ.low.Clear _ from ⟨o, a⟩), ind_neg fun c : _ ∧ _ => o c.2, ind_pos a, add_zero]
    · rw [ind_neg fun c : σ.low.Clear _ => a c.2, ind_neg fun c : _ ∧ _ => a c.1, ind_neg a, add_zero]
  have up : mean (unif (Vec 6 Fq))
      (fun w => ind (σ.low.Clear (leakW w (e (tops w)))) * F (tops w) (lowPart w (e (tops w)))) ≤
      mean (unif (Vec 6 Fq)) fun w => ind (AllPass (leakW w (e (tops w)))) * F (tops w) (lowPart w (e (tops w))) :=
    mean_mono _ fun w _ => mul_le_mul_left (ind_mono fun c => c.2) _
  rw [h1] at up
  rw [h3, h2] at split
  rw [h2] at fin
  generalize ((523383 : ℝ≥0∞) / 8380417) ^ 1536 = C at up split fin
  generalize ∑ a, mean (boxInt 6 197 523382) (F a) = T at up split fin
  have r0 := rate_nonneg σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have small : ENNReal.ofReal (1 - σ.delta) ≤ 1 - .ofReal (σ.low.rate (631 / 523383)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ r0]
    exact ENNReal.ofReal_le_ofReal (by linarith [low_rate_le σ])
  refine (mul_le_mul' small up).trans ?_
  rw [ENNReal.sub_mul fun _ _ => fin, one_mul, tsub_le_iff_right]
  exact split.ge.trans (add_le_add le_rfl (le_of_eq (by ring)))

end ExactSeeds.Proof.One.After
