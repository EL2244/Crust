import LowerBounds.Reject.Talk.Calls.Held.Witness.Chance
/-! # Nine signers among seventeen parties

With the local cut, the protocol of eight pairs meets the premises on calls that hold terms, and it passes as often as the
local cut at nine parties. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65 cut_bounds)
open scoped ENNReal

variable {D : Type} [MeasurableSpace D]

/-- The protocol of eight pairs with the local cut at level `g`. -/
def nine (data : Measure D) (c : D → Fin 256 → ℤ) (g : ℝ) : Held 17 11 256 1 D ℝ Bool (Fin 8) ℝ :=
  pairs data c (cutKeep (setting65 9 data c 6.3 1.41) g 0)

variable {data : Measure D} {c : D → Fin 256 → ℤ}

theorem mldsa65_pairs {keep : D → State 11 256 → ℝ} (hc : ∀ d, IsChallenge (c d)) : (pairs data c keep).Mldsa65 := by
  refine ⟨⟨width_pos, fun j r => ?_, fun b r => by simp [pairs], fun r => ?_, fun j r => ?_⟩, rfl,
    fun d _ => ⟨c d, hc d, rfl⟩, ?_⟩
  · simp only [pairs]; split_ifs <;> norm_num
  · simp [pairs]; norm_num
  · rw [sums_pairs]; norm_num
  · rw [sums_pairs]; exact (mldsa65_setting65 (T := 17) (data := data) (by norm_num) hc).2.2.2

theorem nine_ok [IsProbabilityMeasure data] (hm : Measurable c) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε)
    (hμ0 : 0 ≤ μ) (hμ : ∀ d, ∫⁻ x, ENNReal.ofReal ((setting65 9 data c 6.3 1.41).gauss.ratio 0 (negacyclic (c d)) x ^ (s + 1))
      ∂law ≤ ENNReal.ofReal μ) (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    (nine data c g).Ok ∧ (nine data c g).KeyFree ε ∧ ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ 9 ≤ (nine data c g).pass := by
  set S := setting65 9 data c 6.3 1.41
  have h : S.gauss.PiecesOk := pieces_setting65 (by norm_num)
  have hk := measurable_cutKeep (S := S) (ok_setting65 hm) g 0
  have h0 : ∀ d a, 0 ≤ cutKeep S g 0 d a := fun d a => le_min zero_le_one (mul_nonneg hg (S.gauss.ratio_nonneg 0 _ a))
  have h1 : ∀ d a, cutKeep S g 0 d a ≤ 1 := fun d a => min_le_left _ _
  have cut := fun d => cut_bounds law (S.gauss.measurable_ratio 0 (negacyclic (c d)))
    (S.gauss.ratio_nonneg 0 _) hg hs hμ0 (S.gauss.ratio_mean 0 _ h) (hμ d)
  have hp := pass_pairs (data := data) (c := c) hk h1
  refine ⟨ok_pairs hm hk, fun j => ⟨fun v _ p => if v = yes 17 9 then
    rest (cutKeep S g 0) j p.1.1 p.1.2 p.2.1 * g * S.gauss.pieceDensity 0 p.2.2 else 0, fun v _ => ?_, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    · exact (((measurable_rest hk j).comp (measurable_fst.prodMk measurable_snd.fst)).mul_const g).mul
        ((S.gauss.measurable_pieceDensity 0).comp measurable_snd.snd)
    · exact measurable_const
  · unfold nine
    rw [hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sums_pairs]
    refine lintegral_mono fun d => ?_
    have e : ∀ t x, ∫⁻ u, ∑' v, ∑ k : Fin 1, ∫⁻ z, ENNReal.ofReal (hell (S.density 0 (negacyclic (c d))
        ((pairs data c (cutKeep S g 0)).chance j d x t v k) u z) (if v = yes 17 9 then
          rest (cutKeep S g 0) j d t x * g * S.gauss.pieceDensity 0 z else 0)) ∂volume ∂S.gauss.keyDist 0 =
        ENNReal.ofReal (rest (cutKeep S g 0) j d t x) * ∫⁻ a, ENNReal.ofReal (hell (cutKeep S g 0 d a)
          (g * S.gauss.ratio 0 (negacyclic (c d)) a)) ∂law := fun t x => by
      refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
        (M := {S.gauss with acc := fun _ y => rest (cutKeep S g 0) j d t x * cutKeep S g 0 d (y 0)}) h 0 (negacyclic (c d))
        (fun _ => 0) (rest_nonneg h0 j d t x) (g := g) fun a => by simp only [update_self]; rfl)
      rw [tsum_eq_single (yes 17 9) fun v hv => by simp [Setting.density, chance_pairs h0 h1, hv, hell]]
      simp only [Fin.sum_univ_one, Setting.density, chance_pairs h0 h1, if_true, Gauss.Model.passDensity, update_self]
      rfl
    refine (lintegral_congr fun t => lintegral_congr (e t)).trans_le ?_
    have fin := ((cut d).2.trans_lt ENNReal.ofReal_lt_top).ne
    refine ((lintegral_congr fun t => lintegral_mul_const' _ _ fin).trans (lintegral_mul_const' _ _ fin)).trans_le ?_
    refine (congrArg (· * _) (mean_rest hk h0 h1 j d)).trans_le ?_
    rw [pow_succ _ 8, mul_left_comm]
    refine mul_le_mul_right ((cut d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut d).1 _
  · unfold nine
    rw [hp]
    exact le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ 9) fun d =>
      pow_le_pow_left' (cut d).1 9)

/-- Seventeen parties with eight pair calls that hold the terms act as nine signers. For any distribution of ML-DSA-65
challenges the local cut meets the premises, the nine parties `0, 2, …, 16` have no edge among them, and an attempt
passes at least once in 250. -/
theorem witness_nine {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Held 17 11 256 1 D ℝ Bool (Fin 8) ℝ, P.data = data ∧ (∀ d k, P.chal d k = negacyclic (c d)) ∧
      (∀ b j, j ∈ P.parties b ↔ j.val / 2 = b.val) ∧ (∀ b r, P.callShare b r = 1 / 9) ∧
      (∀ j r, P.share j r = if j = 16 then 1 / 9 else 0) ∧ (∀ b, P.callSpread b = hard) ∧
      (∀ j r, P.spread j r = if j = 16 then hard r else 0) ∧ P.Ok ∧ P.Mldsa65 ∧ P.KeyFree (1 / 2 ^ 64) ∧
      P.NoEdge {j | j.val % 2 = 0} ∧ #({j | j.val % 2 = 0} : Finset (Fin 17)) = 9 ∧ 1 / ((250 : ℕ) : ℝ≥0∞) ≤ P.pass := by
  obtain ⟨h1, h2, h3⟩ := nine_ok (data := data) (g := 0.5429) (ε := 1 / 2 ^ 64) (s := 86) hm (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun d => Gauss.moment_equal (T := 9) (data := PMF.pure ()) (c := fun _ => c d)
      (acc := fun _ _ => 0) (by norm_num) (fun _ => hc d) 86 (y₁ := 0.5826) (y₂ := 0.4645) (X₁ := 4.102) (X₂ := 7.412)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 ())
    (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  refine ⟨nine data c 0.5429, rfl, fun _ _ => rfl, fun b j => by simp [nine, pairs, pair], fun _ _ => by simp [nine, pairs],
    fun _ _ => by simp [nine, pairs], fun _ => rfl, fun _ _ => rfl, h1, mldsa65_pairs hc, h2, ?_, by decide, le_trans ?_ h3⟩
  · change ∀ b, ∀ i ∈ _, ∀ j ∈ _, i ∈ pair b → j ∈ pair b → i = j
    decide
  · rw [← ENNReal.ofReal_pow (by norm_num)]
    exact Gauss.one_div_le_ofReal (by norm_num) (by norm_num)

end LowerBounds.Reject.Talk.Held
