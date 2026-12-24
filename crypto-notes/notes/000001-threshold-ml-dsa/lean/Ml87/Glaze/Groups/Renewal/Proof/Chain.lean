import Ml87.Glaze.Groups.Renewal.Proof.Normals
/-! # The chain of splits -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open MeasureTheory ProbabilityTheory Finset Real Classical Function
variable {κ : Type} [Fintype κ]

instance : IsProbabilityMeasure (normals κ) := by unfold normals; infer_instance

/-- An orthogonal map in each coefficient. -/
def turn (a b c d : κ → ℝ) (z : (κ → ℝ) × (κ → ℝ)) : (κ → ℝ) × (κ → ℝ) := (fun k => a k * z.1 k + b k * z.2 k, fun k => c k * z.1 k + d k * z.2 k)
omit [Fintype κ] in
theorem measurable_turn (a b c d : κ → ℝ) : Measurable (turn a b c d) := by unfold turn; fun_prop
theorem map_turn {a b c d : κ → ℝ} (h : ∀ k, a k ^ 2 + b k ^ 2 = 1 ∧ c k ^ 2 + d k ^ 2 = 1 ∧ a k * c k + b k * d k = 0) :
    ((normals κ).prod (normals κ)).map (turn a b c d) = (normals κ).prod (normals κ) := by
  have e := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ (fun _ => gaussianReal 0 1) fun _ => gaussianReal 0 1).map_eq
  have one (k : κ) : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (mix (a k) (b k) (c k) (d k)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    simpa [normal] using map_mix (u := 1) (v := 1) (u' := 1) (v' := 1) zero_le_one zero_le_one (by simpa using (h k).1) (by simpa using (h k).2.1) (by simpa using (h k).2.2)
  have all := Measure.pi_map_pi (μ := fun _ : κ => (gaussianReal 0 1).prod (gaussianReal 0 1)) (f := fun k => mix (a k) (b k) (c k) (d k))
    (hμ := fun k => by rw [one]; infer_instance) fun k => (mix ..).measurable.aemeasurable
  simp only [one] at all
  rw [normals, ← e, Measure.map_map (measurable_turn ..) (MeasurableEquiv.measurable _)]
  conv_rhs => rw [← all, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

theorem map_left {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {f : X → W} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
/-- Two maps that agree up to a change of the last two draws, which may read the first. -/
theorem map_congr {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f g : (X × Y) × Y → W} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, ∃ R : Y × Y → Y × Y, Measurable R ∧ (ν.prod ν).map R = ν.prod ν ∧ ∀ y, f ((x, y.1), y.2) = g ((x, (R y).1), (R y).2)) :
    ((μ.prod ν).prod ν).map f = ((μ.prod ν).prod ν).map g := by
  have e (f : (X × Y) × Y → W) (hf : Measurable f) (s : Set W) (hs : MeasurableSet s) :
      ((μ.prod ν).prod ν).map f s = ∫⁻ x, (ν.prod ν) {y | f ((x, y.1), y.2) ∈ s} ∂μ := by
    rw [← ((measurePreserving_prodAssoc μ ν ν).symm _).map_eq, Measure.map_map hf (MeasurableEquiv.measurable _),
      Measure.map_apply (hf.comp (MeasurableEquiv.measurable _)) hs, Measure.prod_apply ((hf.comp (MeasurableEquiv.measurable _)) hs)]
    rfl
  ext s hs
  rw [e f hf s hs, e g hg s hs]
  refine lintegral_congr fun x => ?_
  obtain ⟨R, m, k, same⟩ := h x
  have := Measure.map_apply (μ := ν.prod ν) m ((by fun_prop : Measurable fun y : Y × Y => g ((x, y.1), y.2)) hs)
  rw [k] at this
  simp only [same]; exact this.symm

variable (ρ p₀ : κ → ℝ) (price : ℕ → Seen κ → κ → ℝ)
/-- The steps of the two sides. -/
def stepR (e : ℕ) (y : (Seen κ × (κ → ℝ)) × (κ → ℝ)) : Seen κ × (κ → ℝ) :=
  let P := y.1.1.2.2; let p := price e y.1.1; let a k := √(1 / p k - 1 / P k) * y.2 k
  if Bears P p then ((y.1.1.1, update y.1.1.2.1 (e + 1) (y.1.2 + a), P - p), fun k => y.1.2 k - a k * p k / (P k - p k)) else y.1
def stepF (e : ℕ) (y : Seen κ × (κ → ℝ)) : Seen κ :=
  let p := price e y.1
  if Bears y.1.2.2 p then (y.1.1, update y.1.2.1 (e + 1) fun k => y.1.1 k - y.2 k / √(p k), y.1.2.2 - p) else y.1
theorem reduced_succ (e : ℕ) : reduced ρ p₀ price (e + 1) = ((reduced ρ p₀ price e).prod (normals κ)).map (stepR price e) := rfl
theorem fresh_succ (e : ℕ) : fresh ρ p₀ price (e + 1) = ((fresh ρ p₀ price e).prod (normals κ)).map (stepF price e) := rfl
/-- The noise of the kept look, in units of its deviation, and a standard value where a precision is left. -/
def noise (y : Seen κ × (κ → ℝ)) : Seen κ × (κ → ℝ) := (y.1, fun k => √(y.1.2.2 k) * (y.1.1 k - y.2 k))
def cut (y : Seen κ × (κ → ℝ)) : Seen κ × (κ → ℝ) := (y.1, fun k => if 0 < y.1.2.2 k then y.2 k else 0)
/-- The step of the reduction, read on the noise. -/
def stepN (e : ℕ) (y : (Seen κ × (κ → ℝ)) × (κ → ℝ)) : Seen κ × (κ → ℝ) :=
  if Bears y.1.1.2.2 (price e y.1.1) then noise (stepR price e ((y.1.1, fun k => y.1.1.1 k - y.1.2 k / √(y.1.1.2.2 k)), y.2)) else y.1

omit [Fintype κ] in
theorem measurable_noise : Measurable (noise (κ := κ)) := by unfold noise; fun_prop
omit [Fintype κ] in
theorem measurable_cut : Measurable (cut (κ := κ)) :=
  measurable_fst.prodMk (Measurable.of_eval fun k => Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const)
variable {price} (hm : ∀ e, Measurable (price e))
include hm
theorem bears_set (e : ℕ) : MeasurableSet {x : Seen κ | Bears x.2.2 (price e x)} := by
  have := hm e
  simp only [Bears, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun k => (measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))
theorem measurable_stepR (e : ℕ) : Measurable (stepR price e) := by
  have := hm e
  exact Measurable.ite (measurable_fst.fst (bears_set hm e)) (by fun_prop) measurable_fst
theorem measurable_stepF (e : ℕ) : Measurable (stepF price e) := by
  have := hm e
  exact Measurable.ite (measurable_fst (bears_set hm e)) (by fun_prop) measurable_fst
theorem measurable_stepN (e : ℕ) : Measurable (stepN price e) :=
  Measurable.ite (measurable_fst.fst (bears_set hm e)) (measurable_noise.comp ((measurable_stepR hm e).comp (by fun_prop))) measurable_fst
theorem fresh_prob (e : ℕ) : IsProbabilityMeasure (fresh ρ p₀ price e) := by
  induction e with
  | zero => exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  | succ e ih => exact (Measure.isProbabilityMeasure_map_iff (measurable_stepF hm e).aemeasurable).2 inferInstance
theorem reduced_prob (e : ℕ) : IsProbabilityMeasure (reduced ρ p₀ price e) := by
  induction e with
  | zero => exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  | succ e ih => exact (Measure.isProbabilityMeasure_map_iff (measurable_stepR hm e).aemeasurable).2 inferInstance
omit hm

omit [Fintype κ] in
theorem noise_step (e : ℕ) : noise ∘ stepR price e = stepN price e ∘ Prod.map noise id := funext fun y => by
  by_cases b : Bears y.1.1.2.2 (price e y.1.1)
  · refine Eq.trans (congrArg (fun ω => noise (stepR price e ((y.1.1, ω), y.2))) (funext fun k => ?_)) (if_pos b).symm
    have := (sqrt_pos.2 ((b k).1.trans_le (b k).2)).ne'
    simp only [Prod.map, noise]; field_simp; ring
  · exact (congrArg noise (if_neg b)).trans (if_neg b).symm

/-- The algebra of one split. -/
theorem split_roots {p P : ℝ} (hp : 0 < p) (h : p ≤ P) (y z : ℝ) :
    √(p / P) ^ 2 + (-√(1 - p / P)) ^ 2 = 1 ∧ y / √P - √(1 / p - 1 / P) * z = (√(p / P) * y + -√(1 - p / P) * z) / √p ∧
      √(P - p) * (y / √P + √(1 / p - 1 / P) * z * p / (P - p)) = if 0 < P - p then √(1 - p / P) * y + √(p / P) * z else 0 := by
  have hP := hp.trans_le h
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ p = a ^ 2 := ⟨√p, sqrt_pos.2 hp, (sq_sqrt hp.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ P = c ^ 2 := ⟨√P, sqrt_pos.2 hP, (sq_sqrt hP.le).symm⟩
  obtain ⟨b, hb, e⟩ : ∃ b, 0 ≤ b ∧ c ^ 2 - a ^ 2 = b ^ 2 := ⟨√_, sqrt_nonneg _, (sq_sqrt (sub_nonneg.2 h)).symm⟩
  rw [show a ^ 2 / c ^ 2 = (a / c) ^ 2 by ring, show 1 - (a / c) ^ 2 = (b / c) ^ 2 by field_simp; linarith,
    show 1 / a ^ 2 - 1 / c ^ 2 = (b / (a * c)) ^ 2 by field_simp; linarith, e]
  simp only [sqrt_sq ha.le, sqrt_sq hc.le, sqrt_sq hb, sqrt_sq (div_nonneg ha.le hc.le), sqrt_sq (div_nonneg hb hc.le), sqrt_sq (div_nonneg hb (mul_pos ha hc).le)]
  refine ⟨by field_simp; linarith, by field_simp; ring, ?_⟩
  split_ifs with pos
  · have : b ≠ 0 := fun z => by simp [z] at pos
    field_simp
  · simp [show b = 0 from pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (not_lt.1 pos) (sq_nonneg b))]
/-- The algebra of the first look. -/
theorem first_roots {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (h : p ≤ 1 / r ^ 2) (y z : ℝ) : let P := 1 / r ^ 2 - p; let ω := √(1 / p + 1 / P) * z
    (r * √p) ^ 2 + (r * √P) ^ 2 = 1 ∧ r * y + r ^ 2 * P * ω = (r * √p * y + r * √P * z) / √p ∧
      √P * (r * y + r ^ 2 * P * ω - ω) = if 0 < P then r * √P * y + -(r * √p) * z else 0 := by
  intro P ω
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ p = a ^ 2 := ⟨√p, sqrt_pos.2 hp, (sq_sqrt hp.le).symm⟩
  obtain ⟨b, hb, e⟩ : ∃ b, 0 ≤ b ∧ P = b ^ 2 := ⟨√_, sqrt_nonneg _, (sq_sqrt (sub_nonneg.2 h)).symm⟩
  have one : r ^ 2 * (a ^ 2 + b ^ 2) = 1 := by rw [← e]; simp only [P]; field_simp; ring
  simp only [ω, e, sqrt_sq ha.le, sqrt_sq hb]
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨by linarith, by field_simp; ring, by simp⟩
  rw [show 1 / a ^ 2 + 1 / b ^ 2 = (1 / (r * a * b)) ^ 2 by field_simp; linarith, sqrt_sq (by positivity), if_pos (by positivity)]
  exact ⟨by linarith, by field_simp, by field_simp; linear_combination z * one⟩

theorem chain : Chain := fun κ _ ρ p₀ price h hm e => by
  have key : (reduced ρ p₀ price e).map noise = ((fresh ρ p₀ price e).prod (normals κ)).map cut := by
    induction e with
    | zero =>
      have t := map_turn (a := fun k => ρ k * √(p₀ k)) (b := fun k => ρ k * √(1 / ρ k ^ 2 - p₀ k)) (c := fun k => ρ k * √(1 / ρ k ^ 2 - p₀ k)) (d := fun k => -(ρ k * √(p₀ k)))
        fun k => have := (first_roots (h k).1 (h k).2.1 (h k).2.2 0 0).1; ⟨this, by linarith, by ring⟩
      rw [reduced, fresh, Measure.map_map measurable_noise (by fun_prop), map_left _ _ (by fun_prop), Measure.map_map measurable_cut (by fun_prop)]
      conv_rhs => rw [← t, Measure.map_map (measurable_cut.comp (by fun_prop)) (measurable_turn ..)]
      refine congrArg (Measure.map · _) (funext fun y => Prod.ext (Prod.ext (funext fun k => ?_) rfl) (funext fun k => ?_))
      · exact (first_roots (h k).1 (h k).2.1 (h k).2.2 (y.1 k) (y.2 k)).2.1
      · exact (first_roots (h k).1 (h k).2.1 (h k).2.2 (y.1 k) (y.2 k)).2.2
    | succ e ih =>
      have := fresh_prob ρ p₀ hm e
      have := reduced_prob ρ p₀ hm e
      rw [reduced_succ, Measure.map_map measurable_noise (measurable_stepR hm e), noise_step, ← Measure.map_map (measurable_stepN hm e) (measurable_noise.prodMap measurable_id),
        ← map_left _ _ measurable_noise, ih, map_left _ _ measurable_cut, Measure.map_map (measurable_stepN hm e) (measurable_cut.prodMap measurable_id), fresh_succ,
        map_left _ _ (measurable_stepF hm e), Measure.map_map measurable_cut ((measurable_stepF hm e).prodMap measurable_id)]
      refine map_congr _ _ ((measurable_stepN hm e).comp (measurable_cut.prodMap measurable_id)) (measurable_cut.comp ((measurable_stepF hm e).prodMap measurable_id)) fun x => ?_
      by_cases b : Bears x.2.2 (price e x)
      · refine ⟨_, measurable_turn .., map_turn (a := fun k => √(price e x k / x.2.2 k)) (b := fun k => -√(1 - price e x k / x.2.2 k))
          (c := fun k => √(1 - price e x k / x.2.2 k)) (d := fun k => √(price e x k / x.2.2 k))
          fun k => have := (split_roots (b k).1 (b k).2 0 0).1; ⟨this, by linarith, by ring⟩, fun y => ?_⟩
        simp only [comp, Prod.map, id, stepN, stepR, stepF, cut, noise, if_pos b, turn, if_pos ((b _).1.trans_le (b _).2)]
        refine Prod.ext (Prod.ext rfl (Prod.ext (congrArg (update x.2.1 (e + 1)) (funext fun k => ?_)) rfl)) (funext fun k => ?_)
        · rw [← (split_roots (b k).1 (b k).2 (y.1 k) (y.2 k)).2.1, Pi.add_apply]; ring
        · refine Eq.trans ?_ (split_roots (b k).1 (b k).2 (y.1 k) (y.2 k)).2.2
          simp only [Pi.sub_apply]; ring
      · exact ⟨Prod.swap, measurable_swap, Measure.prod_swap, fun y => by simp only [comp, Prod.map, id, stepN, stepF, cut, if_neg b, Prod.snd_swap]⟩
  have := fresh_prob ρ p₀ hm e
  refine ⟨?_, this⟩
  rw [show (Prod.fst : Seen κ × (κ → ℝ) → _) = Prod.fst ∘ noise from rfl, ← Measure.map_map measurable_fst measurable_noise, key, Measure.map_map measurable_fst measurable_cut]
  exact (Measure.map_fst_prod ..).trans (by simp)

end Glaze.Game.Joined.Renewal
