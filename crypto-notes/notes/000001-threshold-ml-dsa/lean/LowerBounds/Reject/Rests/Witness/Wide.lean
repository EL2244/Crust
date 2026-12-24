import LowerBounds.Reject.Rests.Witness.Basic
import LowerBounds.Reject.Masked.Proof.Tens
/-! # The cut on independent parts beside further hidden vectors -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Vec hell negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

theorem pull (S : Model T R n M D) (S' : Model T R n T D) (hs : S'.spread = S.spread) {e : Fin T → Fin M} (he : Injective e) :
    MeasurePreserving (fun E : Fin M → Vec R n => E ∘ e) S.hidden S'.hidden := by
  have hm : Measurable fun E : Fin M → Vec R n => E ∘ e := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  rw [Model.hidden, Model.hidden, hs, ← map_rows (α := Fin M × (Fin R × Fin n)) id injective_id fun c => S.spread c.1,
    ← map_rows (α := Fin M × (Fin R × Fin n)) (fun p : Fin T × (Fin R × Fin n) => (e p.1, p.2)) (he.prodMap injective_id)
      fun c => S.spread c.1, Measure.map_map hm (by fun_prop)]
  rfl

/-- The error of the cut on independent parts, from a bound on the moments of the ratios. -/
theorem apart_error {S : Model T R n T D} {τ : ℝ} (hS : S.Ok τ) {g : ℝ≥0} {μ ε : ℝ} {s : ℕ} (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal ((gauss S).ratio j (S.chal d) x ^ (s + 1)) ∂(gauss S).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ ^ T)) (d : D) :
    ENNReal.ofReal (g - g ^ (s + 1) * μ ^ T) ≤ ∫⁻ E, ∫⁻ y, (min 1 (g * tilt S (own T) d E y) : ℝ≥0) ∂S.pieces ∂S.hidden ∧
      ∫⁻ E, ∫⁻ y, ENNReal.ofReal (hell (min 1 (g * tilt S (own T) d E y) : ℝ≥0) (g * tilt S (own T) d E y : ℝ≥0))
        ∂S.pieces ∂S.hidden ≤ ENNReal.ofReal (ε * (g - g ^ (s + 1) * μ ^ T)) := by
  have hr := (gauss S).measurable_ratio
  have r0 := (gauss S).ratio_nonneg
  have cut := Gauss.cut_bounds (Measure.pi (gauss S).stateDist) (f := fun x => ∏ j, (gauss S).ratio j (S.chal d) (x j))
    (Finset.measurable_prod _ fun j _ => (hr j _).comp (measurable_pi_apply j)) (fun x => prod_nonneg fun j _ => r0 j _ _)
    (μ := μ ^ T) g.coe_nonneg hs (by positivity) (by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun j _ => r0 j _ _]
      rw [Gauss.lintegral_pi_prod (gauss S).stateDist fun j => (hr j _).ennreal_ofReal]
      simp [(gauss S).ratio_mean _ _ (piecesOk hS)]) (by
      simp_rw [← prod_pow, ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (r0 j _ _) _]
      rw [Gauss.lintegral_pi_prod (gauss S).stateDist fun j => ((hr j _).pow_const _).ennreal_ofReal, ENNReal.ofReal_pow hμ0]
      simpa using prod_le_prod' (s := univ) fun j _ => hμ j d)
  have ht : Measurable fun p : (Fin T → Vec R n) × (Fin T → Vec R n) => g * tilt S (own T) d p.1 p.2 := by
    simpa only [comp_def] using ((measurable_tilt hS (own T)).comp (measurable_prodMk_left (x := d))).const_mul g
  have hc := (measurable_const (a := (1 : ℝ≥0))).min ht
  constructor
  · refine cut.1.trans_eq (Eq.trans (lintegral_congr fun x => ?_) (lintegral_states hc.coe_nnreal_ennreal).symm)
    rw [← coe_tilt, ← ENNReal.ofReal_coe_nnreal]; simp
  · refine (lintegral_states (Gauss.measurable_hell hc.coe_nnreal_real ht.coe_nnreal_real)).trans_le
      (le_trans (le_of_eq (lintegral_congr fun x => ?_)) (cut.2.trans (ENNReal.ofReal_le_ofReal he)))
    rw [← coe_tilt]; simp

/-- The hidden vectors that `e` names, one for each signer. -/
def named (e : Fin T → Fin M) (h : Fin T) : Fin M → ℝ := Pi.single (e h) 1

/-- The joint cut at 17 signers on the hidden vectors that `e` names. -/
def wide (data : Measure D) (c : D → Fin 256 → ℤ) (e : Fin 17 → Fin M) : Model 17 11 256 M D :=
  cutTest (Even.idle 17 data c (∑ h, named e h) 6.3 1.41) (named e) (Real.toNNReal 0.0474)

theorem wide_facts (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) {e : Fin 17 → Fin M} (he : Injective e) : (wide data c e).Ok 49 ∧ 1 / 22 ≤ (wide data c e).pass ∧
      (∀ k, Reads (wide data c e) (named e) k) ∧ ∀ (ι : Type) (miss : ι → Finset (Fin 17)) (lack : ι → Fin M → ℝ),
        (∀ J, (miss J).Nonempty) → (∀ J h, h ∉ miss J → lack J (e h) = 0) →
          Masked.KeyFree (wide data c e) miss lack (1 / 2 ^ 64) := by
  have hS := Even.idle_ok (T := 17) data hm hc (∑ h, named e h) 6.3 1.41
  have hS' := Even.idle_ok (T := 17) data hm hc (fun _ : Fin 17 => 1) 6.3 1.41
  have hg : ((Real.toNNReal 0.0474 : ℝ≥0) : ℝ) = 0.0474 := Real.coe_toNNReal _ (by norm_num)
  have key := apart_error hS' (g := Real.toNNReal 0.0474) (μ := 1.187 ^ 5 * 1.248 ^ 6) (ε := 1 / 2 ^ 64) (s := 24)
    (by norm_num) (by norm_num)
    (fun j d => Gauss.moment_equal (T := 17) (data := PMF.pure ()) (c := fun _ => c d) (acc := fun _ _ => 0) (by norm_num)
      (fun _ => hc d) 24 (y₁ := 0.9367) (y₂ := 0.9188) (X₁ := 1.187) (X₂ := 1.248) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j ())
    (by rw [hg]; exact Gauss.error_le (by norm_num) (by positivity) (by norm_num))
  have same : ∀ d E y, tilt (Even.idle 17 data c (∑ h, named e h) 6.3 1.41) (named e) d E y =
      tilt (Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41) (own 17) d (E ∘ e) y := fun d E y =>
    prod_congr rfl fun h _ => by
      have : comb E (named e h) = comb (E ∘ e) (own 17 h) := by simp [comb, named, own, Pi.single_apply, ite_smul]
      simp only [one, this]; rfl
  have move : ∀ (f : ℝ≥0 → ℝ≥0∞), Measurable f → ∀ d,
      ∫⁻ E, ∫⁻ y, f (tilt (Even.idle 17 data c (∑ h, named e h) 6.3 1.41) (named e) d E y)
        ∂(Even.idle 17 data c (∑ h, named e h) 6.3 1.41).pieces ∂(Even.idle 17 data c (∑ h, named e h) 6.3 1.41).hidden =
      ∫⁻ E, ∫⁻ y, f (tilt (Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41) (own 17) d E y)
        ∂(Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41).pieces
        ∂(Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41).hidden := fun f hf d => by
    simp only [same]
    exact (pull (Even.idle 17 data c (∑ h, named e h) 6.3 1.41) (Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41) rfl
      he).lintegral_comp (Measurable.lintegral_prod_right' (ν := (Even.idle 17 data c (fun _ : Fin 17 => 1) 6.3 1.41).pieces)
        (hf.comp ((measurable_tilt hS' (own 17)).comp (measurable_prodMk_left (x := d)))))
  have m1 : Measurable fun t : ℝ≥0 => min 1 (Real.toNNReal 0.0474 * t) := by fun_prop
  have hp := fun d => (key d).1.trans_eq (move _ m1.coe_nnreal_ennreal d).symm
  have hp' := lintegral_mono (μ := data) hp
  rw [lintegral_const, measure_univ, mul_one] at hp'
  change _ ≤ (wide data c e).pass at hp'
  refine ⟨cutTest_ok hS _ _, le_trans ?_ hp', reads_both hS (fun _ => rfl) _ _, fun ι miss lack hn ho J => ?_⟩
  · rw [hg]
    exact_mod_cast Gauss.one_div_le_ofReal (N := 22) (by norm_num) (by norm_num)
  obtain ⟨G, hG, h⟩ := near (cutTest_ok hS (named e) (Real.toNNReal 0.0474)) (hn J) (ψ := lack J) (v := named e) rfl
    (fun h hh => by simp [named, ho J h hh]) (Real.toNNReal 0.0474)
  refine ⟨G, hG, h.trans (le_trans (lintegral_mono fun d => (move _ (Gauss.measurable_hell m1.coe_nnreal_real
    (by fun_prop : Measurable fun t : ℝ≥0 => Real.toNNReal 0.0474 * t).coe_nnreal_real) d).trans_le (key d).2) ?_)⟩
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact le_trans (by simp [cutTest, Even.idle]) (mul_le_mul_right hp' _)

theorem wide_base (data : Measure D) (c : D → Fin 256 → ℤ) (e : Fin 17 → Fin M) :
    (wide data c e).base 49 = 1280 * 49 * 6.3 ^ 2 / 124000 ^ 2 + 1536 * 49 * 1.41 ^ 2 / 24500 ^ 2 :=
  Favoured.base_idle (T := 17) data c (∑ h, named e h) 6.3 1.41

theorem wide_weight (data : Measure D) (c : D → Fin 256 → ℤ) (e : Fin 17 → Fin M) (r : Fin 11) :
    (wide data c e).weight 49 r ≤ 0.102 := by
  rw [Model.weight, wide_base]
  simp only [wide, cutTest, Even.idle, width65]
  split_ifs <;> norm_num

end LowerBounds.Reject.Rests.Witness
