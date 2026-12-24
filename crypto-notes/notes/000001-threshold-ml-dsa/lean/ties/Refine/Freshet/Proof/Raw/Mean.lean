import Refine.Freshet.Statement.Prepare.Raw
import Freshet.Proof.RowsRaw
/-! # Means taken from above -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Common ShortLived Classical Function MeasureTheory Finset
open _root_.Freshet
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f f' : Ω → ℝ} {ε ε' : ℝ}

theorem Mean.mono (h : Mean μ f ε) (hf : ∀ x, f' x ≤ f x) (he : ε ≤ ε') : Mean μ f' ε' :=
  let ⟨g, i, l, e⟩ := h; ⟨g, i, fun x => (hf x).trans (l x), e.trans he⟩
theorem Mean.const [IsProbabilityMeasure μ] (c : ℝ) : Mean μ (fun _ => c) c := ⟨_, integrable_const c, fun _ => le_rfl, by simp⟩
theorem Mean.add (h : Mean μ f ε) (h' : Mean μ f' ε') : Mean μ (fun x => f x + f' x) (ε + ε') :=
  let ⟨g, i, l, e⟩ := h; let ⟨g', i', l', e'⟩ := h'
  ⟨fun x => g x + g' x, i.add i', fun x => add_le_add (l x) (l' x), (integral_add i i').trans_le (add_le_add e e')⟩
theorem Mean.mul {c : ℝ} (hc : 0 ≤ c) (h : Mean μ f ε) : Mean μ (fun x => c * f x) (c * ε) :=
  let ⟨g, i, l, e⟩ := h
  ⟨fun x => c * g x, i.const_mul c, fun x => mul_le_mul_of_nonneg_left (l x) hc, (integral_const_mul c g).trans_le (mul_le_mul_of_nonneg_left e hc)⟩
theorem Mean.sum [IsProbabilityMeasure μ] {ι : Type} (s : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ s, Mean μ (F i) ε) : Mean μ (fun x => ∑ i ∈ s, F i x) (#s * ε) := by
  induction s using Finset.induction_on with
  | empty => exact (Mean.const 0).mono (fun _ => by simp) (by simp)
  | insert i s hi ih =>
    exact ((h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))).mono (fun x => (sum_insert hi).le)
      (by rw [card_insert_of_notMem hi]; push_cast; linarith)
theorem Mean.nonneg (h : Mean μ f ε) (h0 : ∀ x, 0 ≤ f x) : 0 ≤ ε :=
  let ⟨_, _, l, e⟩ := h; (integral_nonneg fun x => (h0 x).trans (l x)).trans e
theorem Mean.iff (hf : Integrable f μ) : Mean μ f ε ↔ ∫ x, f x ∂μ ≤ ε :=
  ⟨fun ⟨_, i, l, e⟩ => (integral_mono hf i l).trans e, fun e => ⟨f, hf, fun _ => le_rfl, e⟩⟩
theorem Mean.lintegral_le (h : Mean μ f ε) (h0 : ∀ x, 0 ≤ f x) {a b : Ω → ℝ≥0∞} (hab : ∀ x, a x ≤ b x + .ofReal (f x)) :
    ∫⁻ x, a x ∂μ ≤ ∫⁻ x, b x ∂μ + .ofReal ε := by
  obtain ⟨g, i, l, e⟩ := h
  calc _ ≤ ∫⁻ x, b x + .ofReal (g x) ∂μ := lintegral_mono fun x => (hab x).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (l x)))
    _ = ∫⁻ x, b x ∂μ + .ofReal (∫ x, g x ∂μ) := by
      rw [lintegral_add_right' _ i.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => (h0 x).trans (l x))]
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal e)

set_option exponentiation.threshold 512 in
/-- The terms of the core's second bound are affine in the advantages, so Rows.late_terms holds in the mean. -/
theorem late_mean [IsProbabilityMeasure μ] {S : Signer} {W : Widths} (hc : S.cap ≤ 1024) (hk : keyFactor S W (1 / 2 ^ 77) ≤ 1.004)
    (he : endFactor S W (1 / 2 ^ 77) ≤ 1.004) (hb : Core.overBudget S ≤ 1 / 2 ^ 160) (𝒜 : Ω → Core.Adversary S) {q : ℕ}
    (hq : q ≤ 2 ^ 129) {eM eS : ℝ} (hM : 0 ≤ eM) (hkey : Mean μ (fun x => World.rom.mlwe65 (Core.Late.toKey W (𝒜 x))) eM)
    (hsis : ∀ g, Mean μ (fun x => World.rom.stmsis65 (Core.Late.toSis W g (𝒜 x))) eS) :
    Mean μ (fun x => Core.Late.fresh S q + Core.overBudget S + S.cap ^ 2 / 2 ^ 384 +
      keyFactor S W (1 / 2 ^ 77) * World.rom.mlwe65 (Core.Late.toKey W (𝒜 x)) +
      endFactor S W (1 / 2 ^ 77) * (World.rom.stmsis65 (Core.Late.toSis W none (𝒜 x)) + 1 / 2 ^ 200 +
        (1 + Rows.rawE) * (∑ n ∈ range S.cap, World.rom.stmsis65 (Core.Late.toSis W (some n) (𝒜 x)) + Core.Late.fresh S q)))
      (1.004 * eM + 1.005 * (S.cap + 1) * eS + 1.001 / 2 ^ 160) := by
  obtain ⟨-, e0, e1⟩ := Rows.rowsRawNear_core
  have hL : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  have hL0 : (0 : ℝ) ≤ S.cap := Nat.cast_nonneg _
  have hq' : (q : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hS : 0 ≤ eS := (hsis none).nonneg fun _ => ENNReal.toReal_nonneg
  have k0 : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
  have k1 : 0 ≤ endFactor S W (1 / 2 ^ 77) := by unfold endFactor; positivity
  have f0 : 0 ≤ Core.Late.fresh S q := by unfold Core.Late.fresh; positivity
  have f1 : Core.Late.fresh S q ≤ 1 / 2 ^ 240 := by
    unfold Core.Late.fresh
    calc (S.cap : ℝ) * (q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512)
        ≤ 1024 * (2 ^ 129 + 5 * 1024 + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  have c1 : (S.cap : ℝ) ^ 2 / 2 ^ 384 ≤ 1 / 2 ^ 240 :=
    calc (S.cap : ℝ) ^ 2 / 2 ^ 384 ≤ 1024 ^ 2 / 2 ^ 384 := by gcongr
      _ ≤ _ := by norm_num
  have r0 : 0 ≤ 1 + Rows.rawE := by linarith
  have r1 : 1 + Rows.rawE ≤ 1.0001 := by linarith [show (1 : ℝ) / 2 ^ 238 ≤ 0.0001 by norm_num]
  have n2 : 0 ≤ (S.cap : ℝ) * eS := mul_nonneg hL0 hS
  refine (((Mean.const _).add (hkey.mul k0)).add (((((hsis none).add (.const _)).add
    (((Mean.sum (range S.cap) fun n _ => hsis (some n)).add (.const _)).mul r0))).mul k1)).mono (fun _ => le_rfl) ?_
  rw [card_range]
  have m1 := mul_le_mul_of_nonneg_right hk hM
  have s2 : endFactor S W (1 / 2 ^ 77) * (eS + 1 / 2 ^ 200 + (1 + Rows.rawE) * (S.cap * eS + Core.Late.fresh S q)) ≤
      1.004 * (eS + 1 / 2 ^ 200 + 1.0001 * (S.cap * eS + 1 / 2 ^ 240)) :=
    mul_le_mul he (add_le_add le_rfl (mul_le_mul r1 (add_le_add le_rfl f1) (add_nonneg n2 f0) (by norm_num))) (by positivity) (by norm_num)
  have n1 : (1 : ℝ) / 2 ^ 240 + 1 / 2 ^ 160 + 1 / 2 ^ 240 + 1.004 * (1 / 2 ^ 200 + 1.0001 * (1 / 2 ^ 240)) ≤ 1.001 / 2 ^ 160 := by
    norm_num
  nlinarith

instance : IsProbabilityMeasure uniform := by unfold uniform; infer_instance
/-- Under the uniform law, 32 given bytes stand at the head of a stream with chance 2^-256. -/
theorem head_law (l x : Bytes) (s : Fin 32 → Fin 256) : let H := {G : Bytes → Bytes → Flow | ∀ i : Fin 32, G l x i = s i}
    MeasurableSet H ∧ uniform.real H = 1 / 2 ^ 256 := by
  intro H
  let t (i : ℕ) : Set (Fin 256) := {b | ∀ h : i < 32, b = s ⟨i, h⟩}
  have mt (i) : MeasurableSet (t i) := (Set.toFinite _).measurableSet
  have mp : MeasurableSet (Set.pi (range 32 : Finset ℕ) t) := .pi (Finset.countable_toSet _) fun i _ => mt i
  have e : H = eval l ⁻¹' (eval x ⁻¹' Set.pi (range 32 : Finset ℕ) t) :=
    Set.ext fun G => ⟨fun h i _ hi => h ⟨i, hi⟩, fun h i => h i (by simp) i.2⟩
  have mx := measurable_pi_apply (X := fun _ : Bytes => Flow) x mp
  refine ⟨e ▸ measurable_pi_apply l mx, ?_⟩
  have one (i) (hi : i ∈ range 32) : (unif (Fin 256)).toMeasure (t i) = 256⁻¹ := by
    rw [show t i = {s ⟨i, mem_range.1 hi⟩} from Set.ext fun b => ⟨fun h => h _, fun h _ => h⟩, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [unif]
  rw [Measure.real, e, uniform, (measurePreserving_eval_infinitePi _ l).measure_preimage mx.nullMeasurableSet,
    (measurePreserving_eval_infinitePi _ x).measure_preimage mp.nullMeasurableSet, Measure.infinitePi_pi _ fun i _ => mt i, prod_congr rfl one]
  simp only [prod_const, card_range, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
theorem meanApart : MeanApart := by
  refine ⟨fun _ _ _ _ _ => Mean.iff, inferInstance, fun l pk inj => ?_⟩
  intro right
  have cs : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  refine ⟨⟨fun _ x i => if h : i < 32 then invFun pk x ⟨i, h⟩ else 0, ?_⟩, fun ε => ?_⟩
  · simp only [right]
    rw [filter_true_of_mem fun s _ i => by rw [dif_pos i.2, leftInverse_invFun inj], card_univ, cs, div_self (by positivity)]
  let H (s : Fin 32 → Fin 256) := {G : Bytes → Bytes → Flow | ∀ i : Fin 32, G l (pk s) i = s i}
  have e : right = fun G => (∑ s, (H s).indicator (fun _ => (1 : ℝ)) G) / 2 ^ 256 := funext fun G => by
    simp only [right, card_filter, Nat.cast_sum, Set.indicator, H, Set.mem_setOf_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have i (s) : Integrable ((H s).indicator fun _ => (1 : ℝ)) uniform := (integrable_const 1).indicator (head_law l (pk s) s).1
  have v (s) : ∫ G, (H s).indicator (fun _ => (1 : ℝ)) G ∂uniform = 1 / 2 ^ 256 := (integral_indicator_one (head_law l (pk s) s).1).trans (head_law l (pk s) s).2
  rw [e, Mean.iff ((integrable_finset_sum _ fun s _ => i s).div_const _), integral_div, integral_finset_sum _ fun s _ => i s,
    sum_congr rfl fun s _ => v s, sum_const, card_univ, nsmul_eq_mul, cs,
    mul_one_div_cancel (by positivity)]

end Refine.Freshet.Whole.Raw
