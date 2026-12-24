import LowerBounds.Reject.Masked.Proof.Chain
/-! # Small facts for the last step -/
noncomputable section
namespace LowerBounds.Reject.Masked.Final
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (discount)
open scoped ENNReal NNReal InnerProductSpace

theorem tail_pos (K : ℝ) : 0 < tail K := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h

theorem both_nonneg (K ϱ : ℝ) : 0 ≤ both K ϱ := div_nonneg measureReal_nonneg (sq_nonneg _)

/-- The three steps joined: the errors take a fraction of the chance of a pass, and the rest is the weighted mean. -/
theorem finish {p q w : ℝ≥0∞} {I x₁ x₂ y u : ℝ} (hp : p ≤ 1) (h1 : p ≤ q + ENNReal.ofReal y)
    (h2 : q ≤ ENNReal.ofReal (1 / (1 - x₁)) * w + ENNReal.ofReal u * p) (h3 : w ≤ ENNReal.ofReal I) (hI : 0 ≤ I)
    (hy : y ≤ x₂ * p.toReal) (hu : u ≤ x₁) (h0 : 0 ≤ x₁) (h0' : 0 ≤ x₂) (hx : x₁ + x₂ < 1) :
    p ≤ ENNReal.ofReal (I / ((1 - x₁) * (1 - x₁ - x₂))) := by
  have hf : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have a : 0 < 1 - x₁ := by linarith
  have b : 0 < 1 - x₁ - x₂ := by linarith
  have hP : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have key : p ≤ ENNReal.ofReal (1 / (1 - x₁) * I + x₁ * p.toReal + x₂ * p.toReal) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h0, ENNReal.ofReal_toReal hf]
    refine h1.trans (add_le_add (h2.trans ?_) (ENNReal.ofReal_le_ofReal hy))
    gcongr
  rw [ENNReal.le_ofReal_iff_toReal_le hf (by positivity)] at key ⊢
  rw [← div_div, le_div_iff₀ b]
  rw [one_div_mul_eq_div] at key
  linarith

variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j : ℝ}

theorem pass_le_one (h : F.Sound θ Γ b2 l j) : F.pass ≤ 1 := by
  have := h.1
  have e : ∀ d g, ∫⁻ y, (F.acc d g y : ℝ≥0∞) ∂normal β ≤ 1 := fun d g =>
    (lintegral_mono (g := fun _ => 1) fun y => ENNReal.coe_le_one_iff.2 (h.2.2.2.2.1 d g y)).trans (by simp)
  exact (lintegral_mono (g := fun _ => 1) fun d => (lintegral_mono (g := fun _ => 1) (e d)).trans (by simp)).trans (by simp)

/-- The chance of a pass is the mean of the density. -/
theorem pass_eq (h : F.Sound θ Γ b2 l j) :
    F.pass = ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal (F.dens d z g) ∂normal α ∂normal β ∂F.data := by
  refine lintegral_congr fun d => ?_
  have ha : Measurable fun p : Euc α × Euc β => F.acc d p.1 p.2 := h.2.2.2.1.comp measurable_prodMk_left
  have hs : Measurable fun p : Euc β × Euc α => F.acc d p.2 (p.1 - (F.B d).adjoint p.2) :=
    ha.comp (f := fun p : Euc β × Euc α => (p.2, p.1 - (F.B d).adjoint p.2)) (by fun_prop)
  have hr : Measurable fun p : Euc β × Euc α => ratio (F.B d) p.1 p.2 := by unfold ratio; fun_prop
  rw [lintegral_lintegral_swap (f := fun z g => ENNReal.ofReal (F.dens d z g))
    (hs.coe_nnreal_real.mul hr).ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun g => ?_
  have := lintegral_shift ((F.B d).adjoint g) (F := fun z => F.acc d g (z - (F.B d).adjoint g))
    (hs.comp (measurable_prodMk_right (y := g))).coe_nnreal_ennreal
  simp only [add_sub_cancel_right] at this
  rw [this]
  refine lintegral_congr fun z => ?_
  rw [Frame.dens, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, mul_comm, ratio,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

theorem discount_pos {R : ℕ} {n t : ℝ} {w : Fin R → ℝ} (ht : 0 ≤ t) (hw : ∀ r, 0 ≤ w r) (h : ∀ r, 2 * t * w r < n) :
    0 < discount n t w := prod_pos fun r _ => rpow_pos_of_pos (by
  have hn : 0 < n := lt_of_le_of_lt (by have := hw r; positivity) (h r)
  rw [sub_pos, div_lt_one hn]; exact h r) _

/-- A product over the levels whose factors take one value on the first level and another on all later ones. -/
theorem prod_levels {a b : ℝ} (hb : 0 < b) (h : ∑ r, θ r = 1) :
    ∏ r : Fin (L + 1), (if r = 0 then a else b) ^ (θ r / 2) = a ^ (θ 0 / 2) * b ^ ((1 - θ 0) / 2) := by
  rw [Fin.sum_univ_succ] at h
  rw [Fin.prod_univ_succ, if_pos rfl, ← h, add_sub_cancel_left, sum_div, rpow_sum_of_pos hb]
  simp [Fin.succ_ne_zero]

/-- A sum lies under the norm of its roots at an exponent up to 2. -/
theorem sum_le_crowd {κ : Type} (s : Finset κ) {v : κ → ℝ} (hv : ∀ J, 0 ≤ v J) {q : ℝ} (h0 : 0 < q) (h2 : q ≤ 2) :
    ∑ J ∈ s, v J ≤ ((∑ J ∈ s, v J ^ (q / 2)) ^ (1 / q)) ^ 2 := by
  classical
  have sub : (∑ J ∈ s, v J) ^ (q / 2) ≤ ∑ J ∈ s, v J ^ (q / 2) := by
    induction s using Finset.induction_on with
    | empty => simp [zero_rpow (show q / 2 ≠ 0 by positivity)]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (rpow_add_le_add_rpow (hv a) (sum_nonneg fun J _ => hv J) (by positivity) (by linarith)).trans (by linarith)
  have hs : 0 ≤ ∑ J ∈ s, v J := sum_nonneg fun J _ => hv J
  calc ∑ J ∈ s, v J = (((∑ J ∈ s, v J) ^ (q / 2)) ^ (1 / q)) ^ 2 := by
        rw [← rpow_mul hs, ← rpow_natCast, ← rpow_mul hs, show q / 2 * (1 / q) * (2 : ℕ) = 1 by push_cast; field_simp,
          rpow_one]
    _ ≤ _ := by gcongr

/-- The loss `ω` of `proofs/lower-bounds/masked-sharing.md` lies over the one that the proof needs. -/
theorem loss_le {x : ℝ} (h0 : 0 ≤ x) (h : 2 * x < 1) :
    1 / √(1 - x) + 1 / √(1 - 2 * x) - 1 ≤ exp (2 * x - log (1 - 2 * x) / 2) := by
  have a : 0 < 1 - 2 * x := by linarith
  have e : exp (2 * x - log (1 - 2 * x) / 2) = exp (2 * x) * (1 / √(1 - 2 * x)) := by
    rw [exp_sub, sqrt_eq_rpow, rpow_def_of_pos a, mul_one_div, mul_one_div]
  have b : 1 ≤ 1 / √(1 - 2 * x) := by
    rw [one_le_div (sqrt_pos.2 a)]; exact sqrt_le_one.2 (by linarith)
  have c : 1 / √(1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (sqrt_pos.2 (by linarith)), ← sqrt_sq (show 0 ≤ 1 + 2 * x by linarith), ← sqrt_mul (sq_nonneg _)]
    refine one_le_sqrt.2 ?_
    nlinarith [mul_nonneg h0 (show 0 ≤ 3 - 4 * x ^ 2 by nlinarith)]
  have := add_one_le_exp (2 * x)
  rw [e]; nlinarith

variable {R n M : ℕ} {S : Model T R n M D} {τ : ℝ}

theorem weight_nonneg (hτ : 0 < τ) (r : Fin R) : 0 ≤ S.weight τ r := by
  unfold Model.weight Model.base; positivity

/-- A shift of positive length has a polynomial of positive share. -/
theorem exists_weight (h : S.base τ ≠ 0) : (0 : ℝ) < n ∧ ∃ r, S.weight τ r ≠ 0 := by
  obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨?_, r, div_ne_zero hr h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hr
  · exact_mod_cast hn

/-- What a positive joint shift gives. -/
theorem of_shift {v b₀ c κ : ℝ} (hκ : 0 < κ) (h : κ ≤ c * (T * √(v * b₀))) :
    (0 : ℝ) < T ∧ 0 < v * b₀ ∧ (T * √(v * b₀)) ^ 2 = T ^ 2 * (v * b₀) ∧ √(T ^ 2 * (v * b₀)) = T * √(v * b₀) := by
  have hb : T * √(v * b₀) ≠ 0 := fun e => by rw [e, mul_zero] at h; linarith
  have hT : (0 : ℝ) < T := (Nat.cast_nonneg T).lt_of_ne' (left_ne_zero_of_mul hb)
  have hv : 0 < v * b₀ := sqrt_ne_zero'.1 (right_ne_zero_of_mul hb)
  exact ⟨hT, hv, by rw [mul_pow, sq_sqrt hv.le], by rw [sqrt_mul (sq_nonneg _), sqrt_sq hT.le]⟩

end LowerBounds.Reject.Masked.Final
