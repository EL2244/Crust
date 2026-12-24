import LowerBounds.Reject.Talk.Check.Witness.Tail
/-! # The premises can be met with ML-DSA-65's norm bound as the check

At 17 parties the local cut is spoken in turn, and the attempt passes only if each coefficient of the summed response on
the five polynomials of `s₁` lies below `γ₁ - β = 524,092` in absolute value. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell moment_equal)
open scoped ENNReal NNReal

variable {D : Type} [MeasurableSpace D]

/-- The norm bound on the sum of the responses, on the polynomials of `s₁`. -/
def normBound (T : ℕ) : Set (Fin T → Vec 11 256) := {z | ∀ rk : Fin 11 × Fin 256, rk.1.val < 5 → |∑ j, z j rk| < 524092}

/-- The local cut at level `g`, spoken in turn and followed by the norm bound. -/
def norm65 (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) (g : ℝ) : ThenCheck T 11 256 1 D ℝ Bool where
  toPlain := turns65 T data c g
  check _ _ := normBound T

theorem measurableSet_normBound (T : ℕ) : MeasurableSet (normBound T) := by
  simp only [normBound, ofPred_forall]
  exact MeasurableSet.iInter fun rk => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const

theorem exp_tail : exp (-8.93) ≤ 0.34 / 2560 := by
  have h1 : (2.7182818283 : ℝ) ^ 8 ≤ exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8
  have h2 : (2.534 : ℝ) ≤ exp 0.93 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), show (8.93 : ℝ) = 8 + 0.93 by norm_num, exp_add]
  exact le_trans (by norm_num) (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)

variable {data : Measure D} {c : D → Fin 256 → ℤ} {g : ℝ}

theorem fail_le [IsProbabilityMeasure data] (hm : Measurable c) (hg : 0 ≤ g) (d : D) :
    (setting65 17 data c 6.3 1.41).play {x | (∀ i, x i ∈ keeps (cutKeep (setting65 17 data c 6.3 1.41) g) i d) ∧
      resp (setting65 17 data c 6.3 1.41) ((setting65 17 data c 6.3 1.41).chal d 0) x ∉ normBound 17} ≤
        ENNReal.ofReal (0.34 * g ^ 17) := by
  set S := setting65 17 data c 6.3 1.41
  have hp : S.gauss.PiecesOk := pieces_setting65 (by norm_num)
  let E := fun (rk : Fin 11 × Fin 256) (t : ℝ) => {x : Fin 17 → Hold 11 256 ℝ | (∀ i, x i ∈ keeps (cutKeep S g) i d) ∧
    0.000034085 * 524092 ≤ t * ∑ i, resp S (S.chal d 0) x i rk}
  have one : ∀ rk : Fin 11 × Fin 256, rk.1.val < 5 → ∀ t : ℝ, t ^ 2 = 0.000034085 ^ 2 →
      S.play (E rk t) ≤ ENNReal.ofReal (0.34 / 2560 * g ^ 17) := fun rk hr t ht => by
    refine (tail_keep (S := S) (ok_setting65 hm) rfl hp hg d rk t _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hv : ∀ i, (S.gauss.pieceVar i rk.1 : ℝ) = 1 / 17 * 124000 ^ 2 := fun i => by
      rw [S.gauss.coe_pieceVar i hp]; simp [S, setting65, Setting.gauss, Gauss.width65, hr]
    simp only [hv, ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    rw [← exp_nat_mul, mul_left_comm, ← exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right ((exp_le_exp.2 (by norm_num)).trans exp_tail) (by positivity)
  let I := (Finset.univ.filter fun r : Fin 11 => r.val < 5) ×ˢ (Finset.univ : Finset (Fin 256))
  have hI : ∀ rk, rk ∈ I ↔ rk.1.val < 5 := fun rk => by simp [I]
  refine (measure_mono (t := ⋃ rk ∈ I, E rk 0.000034085 ∪ E rk (-0.000034085)) fun x hx => ?_).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun rk hr => (measure_union_le _ _).trans
      (add_le_add (one rk ((hI rk).1 hr) _ rfl) (one rk ((hI rk).1 hr) _ (neg_sq _)))).trans (le_of_eq ?_)))
  · obtain ⟨rk, hr, hb⟩ : ∃ rk : Fin 11 × Fin 256, rk.1.val < 5 ∧ 524092 ≤ |∑ j, resp S (S.chal d 0) x j rk| := by
      simpa [normBound] using hx.2
    refine mem_iUnion₂.2 ⟨rk, (hI rk).2 hr, ?_⟩
    rcases le_abs.1 hb with h | h
    · exact .inl ⟨hx.1, by linarith⟩
    · exact .inr ⟨hx.1, by linarith⟩
  · rw [Finset.card_product, show (Finset.univ.filter fun r : Fin 11 => r.val < 5).card = 5 by decide, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_add (by positivity) (by positivity), nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring

theorem pass_le_add [IsProbabilityMeasure data] (hm : Measurable c) (hg : 0 ≤ g) :
    (turns65 17 data c g).pass ≤ (norm65 17 data c g).pass + ENNReal.ofReal (0.34 * g ^ 17) := by
  have e : ENNReal.ofReal (0.34 * g ^ 17) = ∫⁻ _, ENNReal.ofReal (0.34 * g ^ 17) ∂data := by simp
  rw [e]
  refine le_trans (lintegral_mono fun d => ?_) (lintegral_add_right (μ := data) _ measurable_const).le
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add_right (fail_le hm hg d) _))
  rintro x ⟨tr, k, hx⟩
  obtain rfl := Subsingleton.elim k 0
  by_cases hb : resp (setting65 17 data c 6.3 1.41) ((setting65 17 data c 6.3 1.41).chal d 0) x ∈ normBound 17
  · exact .inl ⟨tr, 0, hx, hb⟩
  · exact .inr ⟨((passes_turns d x tr 0).1 hx).2, hb⟩

/-- The cut followed by the norm bound meets every premise of `AttemptsMldsa65` at 17 parties, and passes between once in
3,500,000 and once in 60,000 attempts. -/
theorem witness (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) :
    (norm65 17 data c 0.423).Ok ∧ Mldsa65 (norm65 17 data c 0.423).toSetting ∧
      (norm65 17 data c 0.423).KeyFree (1 / 2 ^ 64) ∧ 1 / ((3500000 : ℕ) : ℝ≥0∞) ≤ (norm65 17 data c 0.423).pass ∧
      (norm65 17 data c 0.423).pass ≤ 1 / 60000 := by
  obtain ⟨h1, h2, h3⟩ := cut_turns (S := setting65 17 data c 6.3 1.41) (g := 0.423) (s := 63) (μ := 4.243 ^ 5 * 7.828 ^ 6)
    (ε := 0.65 / 2 ^ 64) (ok_setting65 hm) rfl (pieces_setting65 (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun j d => moment_equal (data := PMF.pure ()) (acc := fun _ _ => 0) (by norm_num)
      (fun _ => hc d) 63 (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j ())
    (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  have hok : (norm65 17 data c 0.423).Ok := ⟨h1, fun _ => measurable_snd (measurableSet_normBound 17)⟩
  have hM : Mldsa65 (norm65 17 data c 0.423).toSetting := mldsa65_setting65 (by norm_num) hc
  have ha := pass_le_add (data := data) (g := 0.423) hm (by norm_num)
  have f1 : (turns65 17 data c 0.423).pass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Plain.pass_le_one h1)
  have f2 : (norm65 17 data c 0.423).pass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ThenCheck.pass_le_one hok)
  replace h3 : ENNReal.ofReal _ ^ 17 ≤ (turns65 17 data c 0.423).pass := h3
  rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_le_iff_le_toReal f1] at h3
  rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  have h4 : (0.34 : ℝ) * 0.423 ^ 17 ≤ 0.35 * (0.423 - 0.423 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) ^ 17 := by norm_num
  have h5 : 1 / ((3500000 : ℕ) : ℝ) ≤
      (0.423 - 0.423 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) ^ 17 - 0.34 * 0.423 ^ 17 := by norm_num
  have hk : (norm65 17 data c 0.423).KeyFree (1 / 2 ^ 64) := transfer _ _ _ _ _ _ _ _ _ _ hok h2 (by
    change _ * (turns65 17 data c 0.423).pass ≤ _
    rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨hok, hM, hk, ?_, (attemptsMldsa65 D ℝ Bool).2.2 _ hok hM hk⟩
  rw [← ENNReal.ofReal_toReal f2]
  exact Gauss.one_div_le_ofReal (by norm_num) (by linarith)

end LowerBounds.Reject.Talk.Check
