import LowerBounds.Reject.AnyLaw.Many.Statement
import LowerBounds.Reject.AnyLaw.Covariance.Main
/-! # A uniform index in the data turns many challenges into one -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Many
open MeasureTheory Function Finset
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal NNReal

variable {T J : ℕ} {D U G Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableSpace Ω]

/-- The data with a uniform index. -/
def indexed (J : ℕ) (μ : Measure D) : Measure (D × Fin J) := ∑ k, (J : ℝ≥0∞)⁻¹ • μ.map fun d => (d, k)

theorem lintegral_indexed (μ : Measure D) (f : D × Fin J → ℝ≥0∞) :
    ∫⁻ p, f p ∂indexed J μ = (J : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ d, f (d, k) ∂μ := by
  rw [indexed, lintegral_finsetSum_measure, mul_sum]
  exact sum_congr rfl fun k _ => by rw [lintegral_smul_measure, (measurableEmbedding_prod_mk_right k).lintegral_map, smul_eq_mul]

theorem measurable_pick {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Fin J → D × X → Y}
    (hf : ∀ k, Measurable (f k)) : Measurable fun p : (D × Fin J) × X => f p.1.2 (p.1.1, p.2) :=
  (measurable_from_prod_countable_left (f := fun q : (D × X) × Fin J => f q.2 q.1) hf).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem measurableSet_pick {X : Type} [MeasurableSpace X] {A : Fin J → D × X → Prop}
    (hA : ∀ k, MeasurableSet {p | A k p}) : MeasurableSet {p : (D × Fin J) × X | A p.1.2 (p.1.1, p.2)} :=
  measurableSet_setOfPred.2 (measurable_pick fun k => measurableSet_setOfPred.1 (hA k))

theorem measurableSet_pick' {A : Fin J → D → Prop} (hA : ∀ k, MeasurableSet {d | A k d}) :
    MeasurableSet {p : D × Fin J | A p.2 p.1} :=
  measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun k => measurableSet_setOfPred.1 (hA k))

/-- The protocol that runs `P k` for the index `k` in the data. -/
def mix (P : Fin J → Plain T D U G Ω Msg) (k₀ : Fin J) : Plain T (D × Fin J) U G Ω Msg where
  vol := (P k₀).vol
  data := indexed J (P k₀).data
  key := (P k₀).key
  shift p := (P p.2).shift p.1
  piece j p := (P p.2).piece j p.1
  keep p := (P p.2).keep p.1
  cap p := (P p.2).cap p.1
  coins := (P k₀).coins
  next p := (P p.2).next p.1
  send j p := (P p.2).send j p.1
  verdict p := (P p.2).verdict p.1

variable {P : Fin J → Plain T D U G Ω Msg} {k₀ : Fin J}

theorem mix_ok (h : ∀ k, (P k).Ok) (ha : Alike P) : (mix P k₀).Ok := by
  have hJ : (J : ℝ≥0∞) ≠ 0 := by exact_mod_cast k₀.pos.ne'
  have := (h k₀).1.2.1
  refine ⟨⟨(h k₀).1.1, ⟨?_⟩, (h k₀).1.2.2.1,
    fun j => ⟨measurable_pick fun k => ((h k).1.2.2.2.1 j).1, fun p => ?_⟩, measurable_pick fun k => (h k).1.2.2.2.2.1,
    measurable_pick fun k => (h k).1.2.2.2.2.2.1, measurable_pick fun k => (h k).1.2.2.2.2.2.2.1,
    fun p => (h p.2).1.2.2.2.2.2.2.2.1 p.1, fun p => (h p.2).1.2.2.2.2.2.2.2.2 p.1⟩, (h k₀).2.1,
    fun tr a => measurableSet_pick' fun k => (h k).2.2.1 tr a, fun tr => measurableSet_pick' fun k => (h k).2.2.2.1 tr,
    fun j tr m => measurableSet_pick fun k => (h k).2.2.2.2 j tr m⟩
  · rw [← lintegral_one]
    refine (lintegral_indexed _ _).trans ?_
    simp [ENNReal.inv_mul_cancel hJ]
  · have := ((h p.2).1.2.2.2.1 j).2 p.1
    rwa [(ha p.2 k₀).1] at this

omit [AddCommGroup G] in
theorem mix_run (d : D) (k : Fin J) (x : Fin T → (U × G) × Ω) (t : ℕ) : (mix P k₀).run (d, k) x t = (P k).run d x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Plain.run, Plain.run, ih]; rfl

omit [AddCommGroup G] in
theorem mix_passes (d : D) (k : Fin J) (x : Fin T → (U × G) × Ω) (tr : List Msg) :
    (mix P k₀).Passes (d, k) x tr ↔ (P k).Passes d x tr := by
  simp only [Plain.Passes, mix_run]; rfl

omit [AddCommGroup G] in
theorem mix_piece (ha : Alike P) (j : Fin T) (d : D) (k : Fin J) : (mix P k₀).pieceDist j (d, k) = (P k).pieceDist j d := by
  rw [Parties.pieceDist, Parties.pieceDist, (ha k k₀).1]; rfl

omit [AddCommGroup G] in
theorem mix_play (ha : Alike P) (d : D) (k : Fin J) : (mix P k₀).play (d, k) = (P k).play d := by
  simp only [Plain.play, Parties.stateDist, mix_piece ha, (ha k k₀).2.2.1, (ha k k₀).2.2.2]; rfl

theorem mix_pass (ha : Alike P) : (mix P k₀).pass = (J : ℝ≥0∞)⁻¹ * ∑ k, (P k).pass := by
  refine (lintegral_indexed _ _).trans (congrArg _ (sum_congr rfl fun k _ => ?_))
  simp only [Plain.pass, mix_passes, mix_play ha, (ha k k₀).2.1]; rfl

theorem mix_error (ha : Alike P) (j : Fin T) (S : Fin J → List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0) :
    (mix P k₀).simError j (fun tr p => S p.1.2 tr (p.1.1, p.2)) = (J : ℝ≥0∞)⁻¹ * ∑ k, (P k).simError j (S k) := by
  refine (lintegral_indexed _ _).trans (congrArg _ (sum_congr rfl fun k _ => ?_))
  simp only [Plain.simError, Parties.density, Plain.chance, mix_passes, mix_play ha, (ha k k₀).1, (ha k k₀).2.1,
    (ha k k₀).2.2.1, (ha k k₀).2.2.2]
  rfl

theorem mix_keyFree (ha : Alike P) {ε : ℝ} (hk : KeyFree P ε) : (mix P k₀).KeyFree ε := fun j => by
  obtain ⟨S, hS, he⟩ := hk j
  refine ⟨_, fun tr => measurable_pick fun k => hS k tr, ?_⟩
  rw [mix_error ha, mix_pass ha, mul_left_comm]
  exact mul_le_mul_right he _

theorem mix_kept (ha : Alike P) (δ : ℝ) : ((mix P k₀).kept fun d z => ∏ j, (mix P k₀).low δ j d (z j)) =
    (J : ℝ≥0∞)⁻¹ * ∑ k, (P k).kept fun d z => ∏ j, (P k).low δ j d (z j) := by
  refine (lintegral_indexed _ _).trans (congrArg _ (sum_congr rfl fun k _ => ?_))
  simp only [Parties.kept, Parties.low, (ha k k₀).1, (ha k k₀).2.1, (ha k k₀).2.2.1]
  rfl

theorem plainTests_holds : PlainTests := by
  intro T J D U G Ω Msg _ _ _ _ _ _ _ _ P ε δ h ha hε hk hδ hδ1 hT
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have := AnyLaw.plainTests T _ U G Ω Msg (mix P ⟨0, hJ⟩) ε δ (mix_ok h ha) hε (mix_keyFree ha hk) hδ hδ1 hT
  rw [mix_pass ha, mix_kept ha, mul_left_comm] at this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simpa using hJ.ne')).1 this

theorem attempts_holds : Attempts := by
  intro T N J D Ω Msg _ _ _ P C hN h ha hk
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have := Covariance.attemptsPlain T N _ Ω Msg (mix P ⟨0, hJ⟩) (fun p => C p.2 p.1) hN (mix_ok (fun k => (h k).1) ha)
    ⟨(h _).2.1.1, fun p => (h p.2).2.1.2.1 p.1, (h _).2.1.2.2⟩
    (fun p a => by simpa only [← mix_piece (k₀ := ⟨0, hJ⟩) ha] using (h p.2).2.2 p.1 a) (mix_keyFree ha hk)
  rw [mix_pass ha] at this
  have hJ' : (J : ℝ≥0∞) ≠ 0 := by exact_mod_cast hJ.ne'
  calc ∑ k, (P k).pass = J * ((J : ℝ≥0∞)⁻¹ * ∑ k, (P k).pass) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hJ' (by simp), one_mul]
    _ ≤ J * (1 / N) := mul_le_mul_right this _
    _ = J / N := mul_one_div _ _

end LowerBounds.Reject.AnyLaw.Many
