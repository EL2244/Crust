import MoulinMajority.Live.Hints.Plan
/-! # Rules for mixtures of normal densities -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Classical Real
open scoped ENNReal
variable {σ : ℝ} {ω ω' : ℤ → ℝ≥0∞} {M M' : ℝ≥0∞}

/-- A mixture may be indexed by any countable type. -/
theorem Mixed.of_index {ι : Type} [Countable ι] (a : ι → ℝ≥0∞) (s μ : ι → ℝ) (hs : ∀ j, σ ≤ s j) (hM : ∑' j, a j ≤ M)
    (h : ∀ z : ℤ, ω z ≤ ∑' j, a j * bell (s j) (z - μ j)) : Mixed σ ω M := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have inj : Function.Injective fun j => (f j : ℤ) := fun _ _ e => hf (Int.ofNat_injective e)
  have sum (g : ℤ → ℝ≥0∞) : ∑' n, Function.extend (fun j => (f j : ℤ)) a 0 n * g n = ∑' j, a j * g (f j) := by
    rw [← inj.tsum_eq fun n hn => ?_]
    · exact tsum_congr fun j => by rw [inj.extend_apply]
    · by_contra c
      exact hn (by beta_reduce; rw [Function.extend_apply' _ _ _ c, Pi.zero_apply, zero_mul])
  refine ⟨Function.extend (fun j => (f j : ℤ)) a 0, Function.extend (fun j => (f j : ℤ)) s fun _ => σ,
    Function.extend (fun j => (f j : ℤ)) μ 0, fun n => ?_, ?_, fun z => (h z).trans_eq ?_⟩
  · by_cases c : ∃ j, (f j : ℤ) = n
    · obtain ⟨j, rfl⟩ := c
      rw [inj.extend_apply]; exact hs j
    · rw [Function.extend_apply' _ _ _ c]
  · simpa using (sum fun _ => 1).trans_le (by simpa using hM)
  · rw [sum]
    exact tsum_congr fun j => by rw [inj.extend_apply, inj.extend_apply]
theorem Mixed.bell {s : ℝ} (μ : ℝ) (h : σ ≤ s) : Mixed σ (fun z => bell s (z - μ)) 1 :=
  .of_index (ι := Unit) (fun _ => 1) (fun _ => s) (fun _ => μ) (fun _ => h) (by simp) fun z => by simp
theorem Mixed.add (h : Mixed σ ω M) (h' : Mixed σ ω' M') : Mixed σ (fun z => ω z + ω' z) (M + M') := by
  obtain ⟨a, s, μ, w, c, d⟩ := h
  obtain ⟨a', s', μ', w', c', d'⟩ := h'
  refine .of_index (Sum.elim a a') (Sum.elim s s') (Sum.elim μ μ') (fun j => by cases j; exacts [w _, w' _]) ?_ fun z => ?_
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]; exact add_le_add c c'
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]; exact add_le_add (d z) (d' z)
theorem Mixed.smul (c : ℝ≥0∞) (h : Mixed σ ω M) : Mixed σ (fun z => c * ω z) (c * M) := by
  obtain ⟨a, s, μ, w, e, d⟩ := h
  refine ⟨fun j => c * a j, s, μ, w, ?_, fun z => ?_⟩
  · rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right e _
  · simp only [mul_assoc]
    rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (d z) _
theorem Mixed.mono (h : Mixed σ ω M) (e : ∀ z, ω' z ≤ ω z) (e' : M ≤ M') : Mixed σ ω' M' :=
  let ⟨a, s, μ, w, c, d⟩ := h; ⟨a, s, μ, w, c.trans e', fun z => (e z).trans (d z)⟩
/-- Beyond T the density lies under the density around T, times exp (-T²/2s²). -/
theorem bell_far {s T x : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (h : T ≤ x) : bell s x ≤ .ofReal (exp (-T ^ 2 / (2 * s ^ 2))) * bell s (x - T) := by
  rw [bell, bell, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Smoothing.density, Smoothing.density, ← mul_div_assoc, ← exp_add, ← add_div]
  gcongr
  nlinarith [mul_nonneg hT (sub_nonneg.2 h)]
theorem bell_neg (s x : ℝ) : bell s (-x) = bell s x := by rw [bell, bell, Smoothing.density, Smoothing.density, neg_sq]
theorem Mixed.far {s T : ℝ} (μ : ℝ) (h : σ ≤ s) (hs : 0 < s) (hT : 0 ≤ T) :
    Mixed σ (fun z => Hints.bell s (z - μ) * ind (T ≤ |z - μ|)) (.ofReal (2 * exp (-T ^ 2 / (2 * s ^ 2)))) := by
  refine (((Mixed.bell (μ + T) h).smul (.ofReal (exp (-T ^ 2 / (2 * s ^ 2))))).add
    ((Mixed.bell (μ - T) h).smul (.ofReal (exp (-T ^ 2 / (2 * s ^ 2)))))).mono (fun z => ?_) ?_
  · by_cases c : T ≤ |z - μ|
    · rw [ind_pos c, mul_one]
      rcases le_abs.1 c with c | c
      · exact le_add_right ((bell_far hs hT c).trans_eq (by rw [sub_sub]))
      · refine le_add_left ((bell_neg s _).symm.trans_le ((bell_far hs hT c).trans_eq ?_))
        rw [← bell_neg s (-(z - μ) - T)]; congr 2; ring
    · rw [ind_neg c, mul_zero]; exact zero_le
  · rw [mul_one, two_mul (exp _), ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
theorem mixedRules : MixedRules := fun _ => ⟨fun _ μ h => .bell μ h, fun _ _ _ _ => .add, fun _ _ c => .smul c, fun _ _ _ _ => .mono,
  fun _ μ _ h hs hT => .far μ h hs hT⟩
end MoulinMajority.Live.Hints
