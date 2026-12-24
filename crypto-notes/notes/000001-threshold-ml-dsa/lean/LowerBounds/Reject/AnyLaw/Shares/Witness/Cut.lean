import LowerBounds.Reject.AnyLaw.Shares.Witness.Rates
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Gauss
/-! # The local cut and the test that always passes, on any sharing -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65)
open LowerBounds.Reject.Talk (cutKeep)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

section
variable {S : Talk.Setting T R n 1 D ℝ} {ρ : Fin R → ℝ} {k ω : Fin T → Space M}

theorem kept_cut (h : S.gauss.PiecesOk) {g : ℝ} (hg : 0 ≤ g) (j : Fin T) (d : D) (u : Vec R n) :
    kept S (cutKeep S g) j d u ≤ ENNReal.ofReal g := by
  have hr : Measurable fun y => ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) (u, y)) :=
    ((S.gauss.measurable_ratio j _).comp measurable_prodMk_left).ennreal_ofReal
  have one : ∫⁻ y, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) (u, y)) ∂S.gauss.pieceDist j = 1 := by
    have e : ∀ y, ENNReal.ofReal (S.gauss.pieceDensity j y) * ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) (u, y)) =
        ENNReal.ofReal (S.gauss.pieceDensity j (y + S.gauss.mul (S.chal d 0) u)) := fun y => by
      rw [← ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg j _), Gauss.Model.ratio,
        mul_div_cancel₀ _ (S.gauss.pieceDensity_pos j h _).ne']
    rw [S.gauss.lintegral_pieceDist j h hr, lintegral_congr e,
      lintegral_add_right_eq_self (fun y => ENNReal.ofReal (S.gauss.pieceDensity j y))]
    simpa using (S.gauss.lintegral_pieceDist j h (f := fun _ => 1) measurable_const).symm
  refine (lintegral_mono (g := fun y => ENNReal.ofReal g * ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) (u, y))) fun y =>
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_mul hg)).trans_eq ?_
  rw [lintegral_const_mul _ hr, one, mul_one]

/-- **The local cut against whole parts** is key-free on any sharing, and passes often. -/
theorem cut_shared (hS : S.Ok) (h : S.gauss.PiecesOk) (hT : 0 < T) (hρ : ∀ j r, S.spread j r ^ 2 = (‖k j‖ * ρ r) ^ 2)
    (hω : ∀ j, ‖ω j‖ = 1) (hd : ∀ i j, i ≠ j → ⟪k i, ω j⟫_ℝ = 0) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s)
    (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) x ^ (s + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - T * (g ^ (s + 1) * μ))) :
    (turns S ρ k ω (cutKeep S g)).Ok ∧ (turns S ρ k ω (cutKeep S g)).KeyFree ε ∧
      ENNReal.ofReal (g ^ (T - 1) * (g - T * (g ^ (s + 1) * μ))) ≤ (turns S ρ k ω (cutKeep S g)).pass := by
  have hk := Talk.measurable_cutKeep hS g
  have h0 : ∀ j d a, 0 ≤ cutKeep S g j d a := fun j d a =>
    le_min zero_le_one (mul_nonneg hg (S.gauss.ratio_nonneg j _ a))
  have h1 : ∀ j d a, cutKeep S g j d a ≤ 1 := fun j d a => min_le_left _ _
  have cut := fun j d => Gauss.cut_bounds (S.gauss.stateDist j) (S.gauss.measurable_ratio j (S.chal d 0))
    (S.gauss.ratio_nonneg j _) hg hs hμ0 (S.gauss.ratio_mean j _ h) (hμ j d)
  have hp := le_pass (ω := ω) hS h hρ hk h1 hg (by positivity) hT (kept_cut h hg) fun j d => (cut j d).1
  refine ⟨ok_turns hS h hk hω hd, keyFree_turns hS h hρ hd hk h0 h1 (kept_cut h hg) (fun j d => le_trans (le_of_eq ?_)
    (cut j d).2) (le_trans ?_ (mul_le_mul_right hp _)), hp⟩
  · have := Gauss.Model.error_at (M := {S.gauss with acc := fun _ y => 1 * cutKeep S g j d (y j)}) h j (S.chal d 0)
      (fun _ => 0) zero_le_one (g := g) fun a => by simp only [update_self]; rfl
    simp only [Gauss.Model.passDensity, update_self, one_mul, ENNReal.ofReal_one] at this
    exact this
  · rw [← ENNReal.ofReal_pow hg, ← ENNReal.ofReal_mul (pow_nonneg hg _), ← ENNReal.ofReal_mul hε, mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (pow_nonneg hg _))

/-- If all signers always keep, the attempt always passes. -/
theorem pass_always (hS : S.Ok) (h : S.gauss.PiecesOk) : (turns S ρ k ω fun _ _ _ => 1).pass = 1 := by
  have := hS.1
  rw [pass_turns h (fun _ => measurable_const) fun _ _ _ => le_rfl]
  simp [kept]

/-- It is key-free if the shifts are short against the pieces. -/
theorem keyFree_always (hS : S.Ok) (h : S.gauss.PiecesOk) (hρ : ∀ j r, S.spread j r ^ 2 = (‖k j‖ * ρ r) ^ 2)
    (hd : ∀ i j, i ≠ j → ⟪k i, ω j⟫_ℝ = 0) {ε : ℝ} (hε : 0 ≤ ε) (hμ : ∀ j d,
      ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) x ^ (1 + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal (1 + ε)) :
    (turns S ρ k ω fun _ _ _ => 1).KeyFree ε := by
  refine keyFree_turns (g := 1) (e := ε) hS h hρ hd (fun _ => measurable_const) (fun _ _ _ => zero_le_one)
    (fun _ _ _ => le_rfl) (fun j d u => by simp [kept]) (fun j d => ?_) (by rw [pass_always hS h]; simp)
  have := Covariance.close_gauss (data := S.data) (e := fun d => S.chal d 0) h hε hμ j d
  simp only [Covariance.gaussParties, Real.coe_toNNReal _ (S.gauss.pieceDensity_nonneg j _)] at this
  simpa only [mul_one, one_mul] using this

/-- Parts that are dual to the `ω_j` bound the least eigenvalue. -/
theorem gap_of_dual {Ω Msg : Type} [MeasurableSpace Ω] {P : Protocol T R n M D Ω Msg}
    (hd : ∀ i j, ⟪k i, P.lack j⟫_ℝ = if i = j then 1 else 0) {lam : ℝ} (h0 : 0 ≤ lam) (h : lam * ∑ j, ‖k j‖ ^ 2 ≤ 1) :
    P.Gap lam := fun c => by
  set v := ∑ j, c j • P.lack j
  have e : ∀ i, c i ^ 2 ≤ ‖k i‖ ^ 2 * ‖v‖ ^ 2 := fun i => by
    have : ⟪k i, v⟫_ℝ = c i := by simp [v, inner_sum, real_inner_smul_right, hd]
    rw [← this, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  calc _ ≤ lam * ((∑ j, ‖k j‖ ^ 2) * ‖v‖ ^ 2) := by rw [sum_mul]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => e i) h0
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) h

end

/-- `T` signers with equal pieces of a nonce of widths `σ`, parts of deviations `ϱ j`, and ML-DSA-65 challenges. -/
def setting (T : ℕ) (data : Measure D) (c : D → Fin 256 → ℤ) (σ : Fin 11 → ℝ) (ϱ : Fin T → Fin 11 → ℝ) :
    Talk.Setting T 11 256 1 D ℝ :=
  { Talk.setting65 T data c 0 0 with width := σ, spread := ϱ }

variable {data : Measure D} {c : D → Fin 256 → ℤ} {σ : Fin 11 → ℝ} {ϱ : Fin T → Fin 11 → ℝ}

theorem ok_setting [IsProbabilityMeasure data] (hm : Measurable c) : (setting T data c σ ϱ).Ok :=
  Talk.ok_setting65 (T := T) (data := data) (ρ₁ := 0) (ρ₂ := 0) hm

theorem pieces_setting (hT : 0 < T) (hσ : ∀ r, 0 < σ r) : (setting T data c σ ϱ).gauss.PiecesOk := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  exact ⟨hσ, fun j r => one_div_pos.2 this, fun r => Covariance.sum_inv_le T⟩

theorem moment_setting (hT : 0 < T) (hσ : ∀ r, 0 < σ r) (hc : ∀ d, IsChallenge (c d)) {a y X : ℝ}
    (ha : ∀ j r, ϱ j r ^ 2 / (1 / T * σ r ^ 2) ≤ a) (hy0 : 0 < y) (hy : y ≤ 1 - 2 * a * 49 ^ 2) (hX0 : 0 ≤ X)
    (hX : 1 ≤ y ^ 128 * X ^ 49) (j : Fin T) (d : D) :
    ∫⁻ x, ENNReal.ofReal ((setting T data c σ ϱ).gauss.ratio j ((setting T data c σ ϱ).chal d 0) x ^ (1 + 1))
      ∂(setting T data c σ ϱ).gauss.stateDist j ≤ ENNReal.ofReal (X ^ 11) := by
  let N : Gauss.Model T 11 256 Unit :=
    { Gauss.equal65 T (PMF.pure ()) (fun _ => c d) 0 0 fun _ _ => 0 with width := σ, spread := ϱ }
  have h : ∀ r, y ≤ 1 - (((1 : ℕ) : ℝ) ^ 2 + (1 : ℕ)) * (N.spread j r ^ 2 / (N.share j r * N.width r ^ 2)) * 49 ^ 2 :=
    fun r => by
      have := ha j r
      simp only [N, Gauss.equal65, Nat.cast_one]
      linarith
  refine (Gauss.Model.ratio_moment N j () (pieces_setting (data := data) (c := c) (ϱ := ϱ) hT hσ) (by norm_num)
    (Gauss.short_equal (T := T) (data := PMF.pure ()) (c := fun _ => c d) (ρ₁ := 0) (ρ₂ := 0) (acc := fun _ _ => 0)
      fun _ => hc d) 1 fun r => by linarith [h r]).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (prod_le_prod₀ (g := fun _ => X) (fun r _ => rpow_nonneg (hy0.le.trans (h r)) _)
    fun r _ => Gauss.rpow_le_of_pow hy0 (h r) hX0 hX).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]

theorem narrow_setting (hT : 0 < T) {ρ : Fin 11 → ℝ} {k ω : Fin T → Space M} {keep : Fin T → D → State 11 256 → ℝ} :
    Narrow (turns (setting T data c width65 ϱ) ρ k ω keep) :=
  have hp := pieces_setting (data := data) (c := c) (ϱ := ϱ) hT fun r => by unfold width65; split_ifs <;> norm_num
  Covariance.narrow_of_equal (P := Covariance.gaussParties (setting T data c width65 ϱ).gauss data
    fun d => (setting T data c width65 ϱ).chal d 0) fun j d =>
      (Covariance.pieceDist_gauss hp j d).symm ▸ Covariance.equal_gauss hp rfl (fun _ _ => rfl) j

end LowerBounds.Reject.AnyLaw.Shares.Witness
