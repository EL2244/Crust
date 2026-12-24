import Glaze.Game.Proof.Line.Loops
/-! # Draws on whole numbers that stand for measures on the line -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal
variable {α β β' γ X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The draw `p` stands for the measure `μ`: tests that respect `R` lose at most `ε`. -/
def Shadows (p : PMF β) (μ : Measure X) (R : β → X → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ (F : β → ℝ≥0∞) (G : X → ℝ≥0∞), Measurable G → (∀ x, G x ≤ 1) → (∀ b x, R b x → G x ≤ F b) → ∫⁻ x, G x ∂μ ≤ mean p F + ε
namespace Shadows
variable {p p₁ : PMF β} {μ μ₁ : Measure X} {R R₁ : β → X → Prop} {ε ε' η : ℝ≥0∞}
/-- Tests with values up to 1 suffice. -/
theorem of_le_one (h : ∀ (F : β → ℝ≥0∞) (G : X → ℝ≥0∞), Measurable G → (∀ b, F b ≤ 1) → (∀ x, G x ≤ 1) → (∀ b x, R b x → G x ≤ F b) →
    ∫⁻ x, G x ∂μ ≤ mean p F + ε) : Shadows p μ R ε := fun F G m one r =>
  (h (fun b => min (F b) 1) G m (fun _ => min_le_right ..) one fun b x c => le_min (r b x c) (one x)).trans
    (add_le_add_left (mean_mono _ fun _ _ => min_le_left ..) _)
theorem mono (h : Shadows p μ R ε) (hR : ∀ b ∈ p.support, ∀ x, R b x → R₁ b x) (le : ε ≤ ε') : Shadows p μ R₁ ε' := fun F G m one r => by
  refine (h (fun b => if b ∈ p.support then F b else ⊤) G m one fun b x c => ?_).trans (add_le_add (mean_mono _ fun b hb => (if_pos hb).le) le)
  split_ifs with s
  exacts [r b x (hR b s x c), le_top]
theorem avoid (h : Shadows p μ R ε) {bad : Set X} (hb : μ bad ≤ η) : Shadows p μ (fun b x => R b x ∧ x ∉ bad) (ε + η) := fun F G m one r => by
  have mB := measurableSet_toMeasurable μ bad
  have a := h F ((toMeasurable μ bad)ᶜ.indicator G) (m.indicator mB.compl) (fun x => (Set.indicator_le_self _ _ x).trans (one x)) fun b x c =>
    Set.indicator_apply_le' (fun s => r b x ⟨c, fun t => s (subset_toMeasurable μ bad t)⟩) fun _ => zero_le
  rw [lintegral_indicator mB.compl] at a
  rw [← lintegral_add_compl G mB, add_comm, ← add_assoc]
  refine add_le_add a ((lintegral_mono one).trans ?_)
  rwa [setLIntegral_one, measure_toMeasurable]
theorem near (h : Shadows p μ R ε) (hp : Common.excess p p₁ ≤ η) : Shadows p₁ μ R (ε + η) := of_le_one fun F G m F1 one r =>
  (h F G m one r).trans <| by
    rw [add_comm ε, ← add_assoc]
    exact add_le_add_left ((mean_le_add_excess p p₁ F1).trans (add_le_add_right hp _)) _
theorem below (h : Shadows p μ R ε) (hμ : ∀ G : X → ℝ≥0∞, Measurable G → (∀ x, G x ≤ 1) → ∫⁻ x, G x ∂μ₁ ≤ ∫⁻ x, G x ∂μ + η) :
    Shadows p μ₁ R (ε + η) := fun F G m one r => (hμ G m one).trans ((add_le_add_left (h F G m one r) _).trans_eq (add_assoc ..))
theorem map {f : β → β'} {g : X → Y} (hg : Measurable g) {R' : β' → Y → Prop} (h : Shadows p μ (fun b x => R' (f b) (g x)) ε) :
    Shadows (p.map f) (μ.map g) R' ε := fun F G m one r => by
  rw [lintegral_map m hg, mean_map]
  exact h _ _ (m.comp hg) (fun _ => one _) fun b x c => r _ _ c
theorem prod {p' : PMF β'} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R' : β' → Y → Prop}
    (h : Shadows p μ R ε) (h' : Shadows p' ν R' ε') :
    Shadows (p.bind fun a => p'.map (a, ·)) (μ.prod ν) (fun b x => R b.1 x.1 ∧ R' b.2 x.2) (ε + ε') := fun F G m one r => by
  rw [lintegral_prod _ m.aemeasurable, mean_bind, add_comm ε, ← add_assoc, ← mean_add_const]
  refine h _ _ m.lintegral_prod_right' (fun x => (lintegral_mono fun y => one _).trans (by simp)) fun b x c => ?_
  rw [mean_map]
  exact h' _ _ (m.comp measurable_prodMk_left) (fun _ => one _) fun b' y c' => r (b, b') (x, y) ⟨c, c'⟩
theorem pi {n : ℕ} {p : Fin n → PMF β} {μ : Fin n → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {R : Fin n → β → X → Prop}
    {ε : Fin n → ℝ≥0∞} (h : ∀ i, Shadows (p i) (μ i) (R i) (ε i)) :
    Shadows (each n p) (Measure.pi μ) (fun b x => ∀ i, R i (b i) (x i)) (∑ i, ε i) := by
  induction n with
  | zero =>
    intro F G m one r
    refine (lintegral_mono fun x => ?_).trans ((lintegral_const (mean (each 0 p) F)).trans_le (by simp))
    exact le_mean _ fun b _ => r b x fun i => i.elim0
  | succ n ih =>
    have e : each (n + 1) p = ((p 0).bind fun a => (each n fun i => p i.succ).map (a, ·)).map fun b => Fin.cons b.1 b.2 := by
      rw [each_cons, PMF.map_bind]
      simp only [PMF.map_comp]
      rfl
    rw [e, Unwind.pi_eq_map_cons, Fin.sum_univ_succ]
    exact map Unwind.measurable_finCons_pair (((h 0).prod (ih fun i => h i.succ)).mono (fun b _ x c => Fin.cases c.1 c.2) le_rfl)
theorem lintegral_toMeasure [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β] (p : PMF β) (G : β → ℝ≥0∞) :
    ∫⁻ x, G x ∂p.toMeasure = mean p G := by
  rw [lintegral_countable']
  exact tsum_congr fun x => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), mul_comm]
theorem self [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β] (p : PMF β) : Shadows p p.toMeasure Eq 0 := fun F G m one r => by
  rw [lintegral_toMeasure, add_zero]
  exact mean_mono _ fun b _ => r b b rfl
theorem unif (I : Type) [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    Shadows (Common.unif I) (Glaze.unif I) Eq 0 := fun F G m one r => by
  rw [Turned.lintegral_unif, add_zero]
  exact mean_mono _ fun b _ => r b b rfl
theorem even (lo : ℤ) (k p : ℕ) : Shadows (evenBy lo k) volume[|Set.Ico ((lo : ℝ) / 2 ^ p) ((lo + 2 ^ k) / 2 ^ p)]
    (fun b x => (b : ℝ) ≤ 2 ^ p * x ∧ 2 ^ p * x < b + 1) 0 := fun F G m one r => by
  have S0 : (0 : ℝ) < 2 ^ p := by positivity
  have c : ((2 : ℝ) ^ k) = (2 ^ k : ℕ) := by push_cast; rfl
  have N0 : 0 < 2 ^ k := by positivity
  rw [evenBy, mean_map, mean_unif, Fintype.card_fin, add_zero, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, c,
    Fin.sum_univ_eq_sum_range (fun i => F (lo + i))]
  generalize (2 : ℝ) ^ p = S at *
  generalize 2 ^ k = N at *
  have key (n : ℕ) : ∫⁻ x in Set.Ico (lo / S) ((lo + n) / S), G x ≤ (∑ i ∈ range n, F (lo + i)) * .ofReal S⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rw [← Set.Ico_union_Ico_eq_Ico (b := (lo + n) / S) (by gcongr; linarith) (by gcongr; linarith), sum_range_succ, add_mul]
      refine (lintegral_union_le ..).trans (add_le_add ih ((setLIntegral_mono' measurableSet_Ico fun x hx => r (lo + n) x ?_).trans_eq ?_))
      · obtain ⟨a, b⟩ := hx
        rw [div_le_iff₀' S0] at a
        rw [lt_div_iff₀' S0] at b
        push_cast at *
        exact ⟨a, by linarith⟩
      · rw [setLIntegral_const, Real.volume_Ico]
        congr 2
        push_cast; ring
  refine (mul_le_mul_right (key N) _).trans_eq ?_
  have s0 : ENNReal.ofReal S⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [Real.volume_Ico, show (lo + N) / S - lo / S = N * S⁻¹ by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr s0), mul_mul_mul_comm, ENNReal.inv_mul_cancel s0 ENNReal.ofReal_ne_top, mul_one, mul_comm, div_eq_mul_inv]
/-- From a shadow to the distance of discrete values. -/
theorem mix [Countable γ] [Inhabited γ] [IsProbabilityMeasure μ] (h : Shadows p μ R ε) {k : X → PMF γ} (hk : ∀ c, Measurable (k · c))
    {k' : β → PMF γ} (hR : ∀ b x, R b x → Common.excess (k x) (k' b) ≤ η) : Common.excess (JointTest.mix μ k) (p.bind k') ≤ ε + η :=
  excess_le_of_means fun φ one => by
    rw [Proof.mean_mix μ hk, mean_bind, add_comm ε, ← add_assoc, ← mean_add_const]
    exact h _ _ (Proof.measurable_mean hk fun _ => measurable_const) (fun _ => mean_le_one _ one) fun b x c =>
      (mean_le_add_excess _ _ one).trans (add_le_add_right (hR b x c) _)
theorem excess [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β] (h : Shadows p p₁.toMeasure Eq ε) : Common.excess p₁ p ≤ ε :=
  excess_le_of_means fun φ one => lintegral_toMeasure p₁ φ ▸ h φ φ .of_discrete one fun _ _ e => (congrArg φ e).ge
/-- **Rejection.** -/
theorem reject [IsProbabilityMeasure μ] (h : Shadows p μ R ε) {φ : X → ℝ≥0∞} (m : Measurable φ) (one : ∀ x, φ x ≤ 1) {ok : β → PMF Bool}
    (hR : ∀ b x, R b x → ok b true ≤ φ x + η ∧ φ x ≤ ok b true + η) {a : ℝ≥0∞} (ha : a + (ε + η) ≤ ∫⁻ x, φ x ∂μ) (n : ℕ) (last : β) :
    Shadows (retry n p ok last) ((∫⁻ x, φ x ∂μ)⁻¹ • μ.withDensity φ) (fun b x => R b x ∧ φ x ≠ 0) ((1 - a) ^ n + 2 * (ε + η) / a) :=
  of_le_one fun F G mG F1 G1 r => by
    have test {F : β → ℝ≥0∞} {G : X → ℝ≥0∞} (m : Measurable G) (one : ∀ x, G x ≤ 1) (r : ∀ b x, R b x → G x ≤ F b + η) :
        ∫⁻ x, G x ∂μ ≤ mean p F + (ε + η) := (h _ G m one r).trans_eq (by rw [mean_add_const]; ring)
    have I1 : ∫⁻ x, φ x ∂μ ≤ 1 := (lintegral_mono one).trans (by simp)
    have t1 := test m one fun b x c => (hR b x c).2
    have t2 := test (F := (ok · false)) (G := fun x => 1 - φ x) (measurable_const.sub m) (fun x => tsub_le_self (a := 1)) fun b x c => tsub_le_iff_right.2 <|
      (Draws.true_add_false (ok b)).ge.trans ((add_le_add_left (hR b x c).1 _).trans_eq (by ring))
    have t3 := test (F := fun b => ok b true * F b) (G := fun x => φ x * G x) (m.mul mG) (fun x => mul_le_one' (one x) (G1 x)) fun b x c => by
      by_cases z : φ x = 0
      · simp [z]
      exact (mul_le_mul' (hR b x c).2 (r b x ⟨c, z⟩)).trans ((add_mul ..).trans_le (add_le_add_right (mul_le_of_le_one_right' (F1 b)) _))
    have t4 : ∫⁻ x, φ x * G x ∂μ ≤ ∫⁻ x, φ x ∂μ := lintegral_mono fun x => mul_le_of_le_one_right' (G1 x)
    have t5 : (mean p fun b => ok b true * F b) ≤ mean p (ok · true) := mean_mono _ fun b _ => mul_le_of_le_one_right' (F1 b)
    have o : mean p (ok · true) + mean p (ok · false) = 1 := by rw [← mean_add]; simp only [Draws.true_add_false, mean_const]
    have L (u) (one ha h) := Draws.le_retry p ok (F := F) (u := u) (a := a) one ha h n last
    rw [lintegral_sub m (ne_top_of_le_ne_top ENNReal.one_ne_top I1) (ae_of_all _ one), lintegral_one, measure_univ] at t2
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ m mG]
    simp only [Pi.mul_apply]
    generalize ∫⁻ x, φ x * G x ∂μ = J at *
    generalize ∫⁻ x, φ x ∂μ = I at *
    generalize (mean p fun b => ok b true * F b) = A at *
    generalize mean p (ok · true) = c at *
    generalize mean p (ok · false) = d at *
    generalize ε + η = δ at *
    have fin {x : ℝ≥0∞} (l : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top l
    by_cases a0 : a = 0
    · refine le_add_left (le_add_right ((mul_le_mul_right t4 _).trans ?_))
      rw [a0, tsub_zero, one_pow, mul_comm]
      exact ENNReal.mul_inv_le_one _
    have aI : a ≤ I := le_self_add.trans ha
    have ac : a ≤ c := (ENNReal.add_le_add_iff_right (fin (le_add_self.trans (ha.trans I1)))).1 (ha.trans t1)
    have c0 : c ≠ 0 := fun z => a0 (nonpos_iff_eq_zero.1 (z ▸ ac))
    have I0 : I ≠ 0 := fun z => a0 (nonpos_iff_eq_zero.1 (z ▸ aI))
    have cI : c ≤ I + δ := (ENNReal.add_le_add_iff_right (fin (le_add_self.trans o.le))).1 (o.le.trans ((tsub_le_iff_left.1 t2).trans_eq (by ring)))
    have e : A / c * c = A := ENNReal.div_mul_cancel c0 (fin (le_self_add.trans o.le))
    have u1 : A / c ≤ 1 := ENNReal.div_le_of_le_mul (t5.trans (one_mul _).ge)
    have l := L _ u1 ac e.le
    generalize A / c = u at *
    calc I⁻¹ * J ≤ I⁻¹ * (u * I + 2 * δ) := by
          refine mul_le_mul_right (t3.trans ?_) _
          rw [← e, two_mul, ← add_assoc]
          exact add_le_add_left ((mul_le_mul_right cI _).trans ((mul_add ..).trans_le (add_le_add_right (mul_le_of_le_one_left' u1) _))) _
      _ ≤ u + 2 * δ / a := by
          rw [mul_add, mul_left_comm, ENNReal.inv_mul_cancel I0 (fin I1), mul_one, mul_comm, div_eq_mul_inv]
          gcongr
      _ ≤ _ := (add_le_add_left l _).trans_eq (add_assoc ..)
end Shadows

end Glaze.Game.Line
