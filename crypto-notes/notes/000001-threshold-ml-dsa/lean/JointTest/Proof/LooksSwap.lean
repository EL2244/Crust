import JointTest.Proof.Looks
/-! # Looks at a held secret commute

Two looks in a row are one look at the pair, so their order does not matter. A look passes through a map of the secret and
through a product with an independent draw, and a look whose value nobody reads can be dropped. -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory Common
open scoped ENNReal
variable {X Y β γ : Type} [MeasurableSpace X] [MeasurableSpace Y] [Inhabited β] [Countable β] [Inhabited γ] [Countable γ]

/-- The masses of a kernel are measurable. -/
abbrev Reads {β : Type} (k : X → PMF β) : Prop := ∀ b, Measurable fun x => k x b

omit [Inhabited β] [Countable β] in
theorem Reads.comp {k : Y → PMF β} (hk : Reads k) {f : X → Y} (hf : Measurable f) : Reads fun x => k (f x) :=
  fun b => (hk b).comp hf
/-- A kernel that reads the secret through a discrete value. -/
theorem reads_of_discrete {β D : Type} [MeasurableSpace D] [MeasurableSingletonClass D] [Countable D] {f : X → D}
    (hf : Measurable f) (k : D → PMF β) : Reads fun x => k (f x) := fun b => (measurable_of_countable fun d => k d b).comp hf

/-- Two values drawn apart from one secret. -/
def both {β γ : Type} (k : X → PMF β) (k' : X → PMF γ) (x : X) : PMF (β × γ) := (k x).bind fun b => (k' x).map (b, ·)
omit [MeasurableSpace X] in
theorem both_apply {β γ : Type} (k : X → PMF β) (k' : X → PMF γ) (x : X) (b c) : both k k' x (b, c) = k x b * k' x c := by
  classical
  rw [both, PMF.bind_apply, tsum_eq_single b fun b' hb' => mul_eq_zero_of_right _ (by
    rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun c' => if_neg fun e => hb' (Prod.ext_iff.1 e).1.symm),
    PMF.map_apply, tsum_eq_single c fun c' hc' => by simp [hc'.symm]]
  simp
theorem Reads.both {β γ : Type} {k : X → PMF β} {k' : X → PMF γ} (hk : Reads k) (hk' : Reads k') : Reads (both k k') :=
  fun (b, c) => by simp only [both_apply]; exact (hk b).mul (hk' c)

omit [Countable β] in
theorem posterior_ac (μ : Measure X) (k : X → PMF β) (b : β) : posterior μ k b ≪ μ :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous ..)
omit [Countable β] in
/-- After a look, the value that was shown has positive mass under almost each secret. -/
theorem ae_posterior (μ : Measure X) {k : X → PMF β} (hk : Reads k) (b : β) : ∀ᵐ x ∂posterior μ k b, b ∈ (k x).support :=
  Measure.smul_absolutelyContinuous.ae_le ((ae_withDensity_iff (hk b)).2 (.of_forall fun _ h => h))
omit [Countable β] in
theorem ae_look (μ : Measure X) {k : X → PMF β} (hk : Reads k) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) {r}
    (hr : r ∈ (look μ k).support) : ∀ᵐ x ∂r.2, P x ∧ r.1 ∈ (k x).support := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Filter.Eventually.and ((posterior_ac μ k b).ae_le hP) (ae_posterior μ hk b)

variable (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} {k' : X → PMF γ}

theorem mix_posterior (hk : Reads k) (hk' : Reads k') (b c) :
    mix μ k b * mix (posterior μ k b) k' c = mix μ (both k k') (b, c) := by
  rw [mix_apply μ (hk.both hk')]
  simp only [both_apply]
  rw [← mul_lintegral_posterior μ hk b (hk' c)]
  by_cases hb : mix μ k b = 0
  · rw [hb, zero_mul, zero_mul]
  haveI := posterior_prob μ hk hb
  rw [mix_apply _ hk']
theorem posterior_posterior (hk : Reads k) (hk' : Reads k') {b} (hb : mix μ k b ≠ 0) (c) :
    posterior (posterior μ k b) k' c = posterior μ (both k k') (b, c) := by
  rw [posterior, posterior, posterior, ← mix_posterior μ hk hk', withDensity_smul_measure, smul_smul,
    ENNReal.mul_inv (.inl hb) (.inl (PMF.apply_ne_top _ _)), mul_comm, ← withDensity_mul _ (hk b) (hk' c)]
  simp only [both_apply]; rfl
/-- **Two looks are one look at the pair.** -/
theorem look_look (hk : Reads k) (hk' : Reads k') :
    (look μ k).bind (fun r => (look r.2 k').map fun s => ((r.1, s.1), s.2)) = look μ (both k k') := ext_mean fun φ => by
  rw [mean_bind, mean_look, mean_look, ENNReal.tsum_prod']
  refine tsum_congr fun b => ?_
  rw [mean_map, mean_look, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [← mul_assoc, mix_posterior μ hk hk']
  by_cases hb : mix μ k b = 0
  · rw [← mix_posterior μ hk hk', hb, zero_mul, zero_mul, zero_mul]
  rw [posterior_posterior μ hk hk' hb]
theorem look_both_swap (hk : Reads k) (hk' : Reads k') :
    look μ (both k k') = (look μ (both k' k)).map fun r => (r.1.swap, r.2) := ext_mean fun φ => by
  rw [mean_map, mean_look, mean_look, ← (Equiv.prodComm γ β).tsum_eq]
  refine tsum_congr fun p => ?_
  have e (x) : both k k' x p.swap = both k' k x p := by
    obtain ⟨c, b⟩ := p; rw [Prod.swap, both_apply, both_apply, mul_comm]
  have e' : mix μ (both k k') p.swap = mix μ (both k' k) p := by
    rw [mix_apply μ (hk.both hk'), mix_apply μ (hk'.both hk)]; simp only [e]
  simp only [Equiv.prodComm_apply, posterior, e, e']
/-- **Looks commute.** -/
theorem look_comm (hk : Reads k) (hk' : Reads k') (φ : β → γ → Measure X → ℝ≥0∞) :
    mean (look μ k) (fun r => mean (look r.2 k') fun s => φ r.1 s.1 s.2) =
      mean (look μ k') fun s => mean (look s.2 k) fun r => φ r.1 s.1 r.2 := by
  have a := congrArg (mean · fun t => φ t.1.1 t.1.2 t.2) (look_look μ hk hk')
  have b := congrArg (mean · fun t => φ t.1.2 t.1.1 t.2) (look_look μ hk' hk)
  simp only [mean_bind, mean_map] at a b
  rw [a, b, look_both_swap μ hk hk', mean_map]; rfl
omit [Countable β] [IsProbabilityMeasure μ] in
theorem look_fst : (look μ k).map Prod.fst = mix μ k := by rw [look, PMF.map_comp]; exact PMF.map_id _
omit [Countable β] [IsProbabilityMeasure μ] in
theorem mean_look_fst (φ : β → ℝ≥0∞) : mean (look μ k) (fun r => φ r.1) = mean (mix μ k) φ := by rw [← look_fst, mean_map]
/-- A look and a last draw are one draw of the pair. -/
theorem look_mix (hk : Reads k) (hk' : Reads k') (φ : β → γ → ℝ≥0∞) :
    mean (look μ k) (fun r => mean (mix r.2 k') (φ r.1)) = mean (mix μ (both k k')) fun p => φ p.1 p.2 := by
  rw [← mean_look_fst, ← look_look μ hk hk']
  simp only [mean_bind, mean_map, mean_look_fst]
/-- **A look whose value nobody reads is dropped** before a last draw. -/
theorem look_drop (hk : Reads k) (hk' : Reads k') (φ : γ → ℝ≥0∞) :
    mean (look μ k) (fun r => mean (mix r.2 k') φ) = mean (mix μ k') φ := by
  have := look_comm μ hk hk' fun _ c _ => φ c
  simp only [mean_look_fst, mean_const] at this
  exact this
/-- **A look passes through a map of the secret.** -/
theorem look_map {f : X → Y} (hf : Measurable f) {k : Y → PMF β} (hk : Reads k) :
    look (μ.map f) k = (look μ fun x => k (f x)).map fun r => (r.1, r.2.map f) := by
  rw [look, look, PMF.map_comp, mix_map μ hf hk]
  congr 1; funext b
  simp only [Function.comp, posterior, mix_map μ hf hk, Measure.map_smul _ hf.aemeasurable]
  congr 2
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ hs, withDensity_apply _ (hf hs), setLIntegral_map hs (hk b) hf]
/-- **A look passes through a product with an independent draw.** -/
theorem look_prod (ν : Measure Y) [IsProbabilityMeasure ν] (hk : Reads k) :
    look (μ.prod ν) (fun z => k z.1) = (look μ k).map fun r => (r.1, r.2.prod ν) := by
  have e : mix (μ.prod ν) (fun z => k z.1) = mix μ k := by
    rw [mix_map (μ.prod ν) measurable_fst hk, Measure.map_fst_prod, measure_univ, one_smul]
  rw [look, look, PMF.map_comp, e]
  congr 1; funext b
  simp only [Function.comp, posterior, e, Measure.prod_smul_left]
  rw [prod_withDensity_left (hk b)]
end JointTest.Proof
