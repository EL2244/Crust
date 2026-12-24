import Ml87.Glaze.Centred.Game.Proof.Heavy.Chain
import Ml87.Glaze.Centred.Game.Proof.Heavy.Flat
import Ml87.Glaze.Centred.Game.Proof.Heavy.Close
import Glaze.Proof.Cheaters
import Ml87.Glaze.JointTest.Proof.NonceMix
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Turned` at the constants of ML-DSA-87.
/-! # One cheater's twist -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
namespace Turned

abbrev Shifts := ZMod 32 × ZMod 32
abbrev Coins := Fin 257 → Fin 257 → Fin (2 ^ 26)

theorem mean_keep {α : Type} (y : ℝ) (x : α) (φ : Option α → ℝ≥0∞) :
    mean (keep y x) φ = min (.ofReal (exp (-y))) 1 * φ (some x) + (1 - min (.ofReal (exp (-y))) 1) * φ none := by
  unfold keep
  rw [mean_bind', mean, tsum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp [ENNReal.ofReal, add_comm]

theorem tsum_some {α : Type} (s : PMF (Option α)) (φ : α → ℝ≥0∞) : ∑' a, s (some a) * φ a = mean s fun o => o.elim 0 φ :=
  (Option.some_injective α).tsum_eq (f := fun o => s o * o.elim 0 φ) fun o h => by
    cases o with
    | none => simp at h
    | some a => exact ⟨a, rfl⟩

theorem lintegral_unif {I : Type} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] (F : I → ℝ≥0∞) :
    ∫⁻ j, F j ∂Glaze.unif I = mean (Common.unif I) F := by
  rw [Glaze.unif, lintegral_smul_measure, lintegral_count, mean]
  simp only [unif_apply, ENNReal.tsum_mul_left, smul_eq_mul]

theorem lintegral_tilted_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [SFinite ν] {f : X → ℝ} (hf : Measurable f) (hi : Integrable (fun x => exp (f x)) μ)
    {F : X × Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, .ofReal (exp (f x)) ∂μ) * ∫⁻ p, F p ∂(μ.tilted f).prod ν = ∫⁻ p, .ofReal (exp (f p.1)) * F p ∂μ.prod ν := by
  have pos := integral_exp_pos hi
  rw [Measure.tilted, prod_withDensity_left (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul pos.le, mul_div_cancel₀ _ pos.ne']

theorem measurable_three {X J W : Type} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace W] [Countable J] [Countable W]
    [MeasurableSingletonClass J] [MeasurableSingletonClass W] {H : J → W → ℝ → ℝ≥0∞} (hH : ∀ j ω, Measurable (H j ω))
    {j : X → J} {ω : X → W} {ξ : X → ℝ} (hj : Measurable j) (hω : Measurable ω) (hξ : Measurable ξ) :
    Measurable fun x => H (j x) (ω x) (ξ x) :=
  (measurable_from_prod_countable_right (f := fun p : (J × W) × ℝ => H p.1.1 p.1.2 p.2) fun p => hH p.1 p.2).comp
    ((hj.prodMk hω).prodMk hξ)

instance (t : Fin 257) : IsProbabilityMeasure (long t) := behind'.prob t
instance : IsProbabilityMeasure (projLaw 256 1) := projLaw_prob ..
instance : IsProbabilityMeasure (Glaze.unif Shifts) := unif_prob _
instance : IsProbabilityMeasure shape := by unfold shape; infer_instance

variable (k a : Vec 257)
/-- The image of `a` under the exact rotation. -/
def spun (g : Fin 257 → Normals) : Vec 257 := Twist.rot (fun t => reals (g t)) a

theorem aemeasurable_spun : AEMeasurable (fun g => (g, spun a g)) (Measure.pi long) := by
  refine (measurable_id.prodMk (g := spun a) ?_).aemeasurable
  unfold spun
  simp only [Unwind.rot_eq]
  exact (Twist.measurable_chain (fun t => (behind'.step t).meas) (List.finRange 257)).comp (f := fun g => (g, a))
    (measurable_id.prodMk measurable_const)

theorem measurable_toward : Measurable fun p : ℝ × Vec 257 => toward k p.1 p.2 :=
  towards.1.comp (measurable_const.prodMk measurable_id)

/-- Cosine and turned vectors have the distribution of the inner product and plain vectors. -/
theorem lintegral_aimed (hk : k ≠ 0) {Φ : (Fin 257 → Normals) × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (allAimed a (‖a‖ • toward k p.1 p.2.1) p.2.2, ‖k‖ * ‖a‖ * p.1)
      ∂(projLaw 256 1).prod ((stdGaussian (Vec 257)).prod (Measure.pi long)) =
    ∫⁻ g, Φ (g, ⟪k, spun a g⟫) ∂Measure.pi long := by
  have : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  have m1 : Measurable fun p : ℝ × Vec 257 => (p.1, toward k p.1 p.2) := measurable_fst.prodMk (measurable_toward k)
  have m2 : Measurable fun y : Vec 257 => (⟪direction k, y⟫, y) := by fun_prop
  have T1 := (MeasurePreserving.mk m1 (towards.2 k hk)).prod (MeasurePreserving.id (Measure.pi long))
  have T2 := (m2.measurePreserving (sphereLaw 257)).prod (MeasurePreserving.id (Measure.pi long))
  have mG : Measurable fun r : (ℝ × Vec 257) × (Fin 257 → Normals) => Φ (allAimed a (‖a‖ • r.1.2) r.2, ‖k‖ * ‖a‖ * r.1.1) :=
    hΦ.comp (((extends' a).1.comp ((measurable_fst.snd.const_smul ‖a‖).prodMk measurable_snd)).prodMk (by fun_prop))
  have m : Measurable fun p : Vec 257 × (Fin 257 → Normals) => (allAimed a (‖a‖ • p.1) p.2, ‖a‖ • p.1) :=
    ((extends' a).1.comp ((measurable_fst.const_smul ‖a‖).prodMk measurable_snd)).prodMk (measurable_fst.const_smul ‖a‖)
  have mΨ : Measurable fun q : (Fin 257 → Normals) × Vec 257 => Φ (q.1, ⟪k, q.2⟫) := hΦ.comp (by fun_prop)
  have e1 := T1.lintegral_comp mG
  have e2 := T2.lintegral_comp mG
  have e3 := lintegral_map (μ := (sphereLaw 257).prod (Measure.pi long)) mΨ m
  have e4 := lintegral_map' (μ := Measure.pi long) mΨ.aemeasurable (aemeasurable_spun a)
  rw [← Measure.prodAssoc_prod, lintegral_map_equiv]
  refine (e1.trans e2.symm).trans (.trans ?_ ((e3.symm.trans (by rw [(extends' a).2]; rfl)).trans e4))
  refine lintegral_congr fun p => ?_
  have : ‖k‖ * ‖a‖ * ⟪direction k, p.1⟫ = ⟪k, ‖a‖ • p.1⟫ := by
    rw [direction, real_inner_smul_left, real_inner_smul_right]
    field_simp [norm_ne_zero_iff.2 hk]
  simp only [Prod.map, id, this]

abbrev AllWords := Rotation.spec.Word
instance : MeasurableSpace AllWords := inferInstanceAs (MeasurableSpace Stream)
instance : Countable AllWords := inferInstanceAs (Countable Stream)
instance : MeasurableSingletonClass AllWords := inferInstanceAs (MeasurableSingletonClass Stream)
/-- The words of all vectors. -/
def wordsOf (g : Fin 257 → Normals) : AllWords := fun t => words (g t)
theorem measurable_wordsOf : Measurable wordsOf :=
  Measurable.of_eval fun t => (Twist.measurable_words.comp behind'.meas).comp (measurable_pi_apply t)

/-- The mean of `H` at uniform shifts, the words of plain vectors, and the inner product with the exact rotation behind them. -/
def overall (H : Shifts → AllWords → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (Common.unif Shifts) fun j => ∫⁻ g, H j (wordsOf g) ⟪k, spun a g⟫ ∂Measure.pi long
/-- The words that a proposal draws. -/
def drawn (p : (Shifts × ℝ) × Vec 257 × (Fin 257 → Normals)) : AllWords := extended a (‖a‖ • toward k p.1.2 p.2.1) p.2.2

theorem measurable_drawn : Measurable (drawn k a) :=
  measurable_wordsOf.comp ((extends' a).1.comp
    ((((measurable_toward k).comp (measurable_fst.snd.prodMk measurable_snd.fst)).const_smul ‖a‖).prodMk measurable_snd.snd))

variable {k a}
theorem lintegral_drawn (hk : k ≠ 0) {H : Shifts → AllWords → ℝ → ℝ≥0∞} (hH : ∀ j ω, Measurable (H j ω)) :
    ∫⁻ p, H p.1.1 (drawn k a p) (‖k‖ * ‖a‖ * p.1.2) ∂shape.prod ((stdGaussian (Vec 257)).prod (Measure.pi long)) = overall k a H := by
  have m := measurable_three hH measurable_fst.fst (measurable_drawn k a) (measurable_fst.snd.const_mul (‖k‖ * ‖a‖))
  rw [shape, ← (measurePreserving_prodAssoc ..).symm.lintegral_comp m, lintegral_prod, lintegral_unif]
  · refine congrArg _ (funext fun j => ?_)
    exact lintegral_aimed k a hk (measurable_three hH measurable_const (measurable_wordsOf.comp measurable_fst) measurable_snd)
  · exact (m.comp MeasurableEquiv.prodAssoc.symm.measurable).aemeasurable

theorem overall_le {H H₁ H₂ : Shifts → AllWords → ℝ → ℝ≥0∞} (h₂ : ∀ j ω, Measurable (H₂ j ω))
    (h : ∀ j, ∀ᵐ g ∂Measure.pi long, H j (wordsOf g) ⟪k, spun a g⟫ ≤ H₁ j (wordsOf g) ⟪k, spun a g⟫ + H₂ j (wordsOf g) ⟪k, spun a g⟫) :
    overall k a H ≤ overall k a H₁ + overall k a H₂ := by
  rw [overall, overall, overall, ← mean_add]
  refine mean_mono _ fun j _ => ?_
  have m : Measurable fun q : (Fin 257 → Normals) × Vec 257 => H₂ j (wordsOf q.1) ⟪k, q.2⟫ :=
    measurable_three h₂ measurable_const (measurable_wordsOf.comp measurable_fst) (by fun_prop)
  have m' := m.comp_aemeasurable (aemeasurable_spun a)
  simp only [Function.comp_def] at m'
  rw [← lintegral_add_right' _ m']
  exact lintegral_mono_ae (h j)

theorem lintegral_stays (ψ : AllWords → ℝ≥0∞) :
    ∫⁻ g, ind (Stays (wordsOf g)) * ψ (wordsOf g) ∂Measure.pi long = stay * mean Rotation.spec.law ψ := by
  rw [← lintegral_map (f := fun ω => ind (Stays ω) * ψ ω) .of_discrete measurable_wordsOf, lintegral_countable', mean,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ω => ?_
  rw [Measure.map_apply measurable_wordsOf (measurableSet_singleton ω), ← mul_assoc, ← flat.2.2 ω, mul_right_comm]
  congr 1
  by_cases h : Stays ω
  · rw [ind_pos h, one_mul]
    exact congrArg _ (Set.ext fun g => (and_iff_left h).symm)
  · rw [ind_neg h, zero_mul]
    exact (measure_mono_null (fun g hg => (h hg.2).elim) measure_empty).symm

/-- A twist from its parts. -/
def assemble (ω : AllWords) (κ : Coins) (j : Shifts) : Twist .spec := ⟨ω, κ, j.1, j.2⟩

instance : Countable (Twist .spec) :=
  Function.Surjective.countable (f := fun p : AllWords × Coins × Shifts => assemble p.1 p.2.1 p.2.2) fun w =>
    ⟨(w.word, w.coins, w.shift, w.shift'), rfl⟩

theorem stay_mul (φ : Twist .spec → ℝ≥0∞) : stay * mean Rotation.spec.twist φ =
    overall k a fun j ω _ => ind (Stays ω) * mean (Common.unif Coins) fun κ => φ (assemble ω κ j) := by
  simp only [overall, fun j => lintegral_stays fun ω => mean (Common.unif Coins) fun κ => φ (assemble ω κ j)]
  rw [mean_mul, mean_comm, Rotation.twist, mean_bind']
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [mean_comm, mean_bind']
  refine congrArg _ (funext fun κ => ?_)
  rw [mean_unif_prod]
  simp only [mean_bind', mean_pure', assemble]

variable (ρ : Row) (c : Chal) (σ : ℤ) (t : ℝ) (x : Entry)
/-- The weight of the bound. -/
def boundWeight (j : Shifts) (ξ : ℝ) : ℝ≥0∞ := .ofReal (exp (t * boundAt ρ σ x j ξ))
/-- The coins of the rounding and the last coin. -/
def lastCoins (j : Shifts) (ω : AllWords) (ξ : ℝ) : PMF (Option (Twist .spec)) := (Common.unif Coins).bind fun κ =>
  if Stays ω then keep (t * (boundAt ρ σ x j ξ - utmost ρ c σ x (assemble ω κ j) * unit)) (assemble ω κ j) else pure none

theorem turned_eq : turned ρ c σ t x =
    mix ((shape.tilted fun y => t * bound ρ c σ x y).prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) fun p =>
      lastCoins ρ c σ t x p.1.1 (drawn (padded ρ c σ x) (dir x) p) (‖padded ρ c σ x‖ * ‖dir x‖ * p.1.2) := rfl

theorem continuous_boundAt (j : Shifts) : Continuous (boundAt ρ σ x j) := by
  unfold boundAt excess; fun_prop
theorem measurable_boundWeight (j : Shifts) : Measurable (boundWeight ρ σ t x j) := by
  have := (continuous_boundAt ρ σ x j).measurable
  unfold boundWeight; fun_prop

theorem measurable_mean_lastCoins (φ : Option (Twist .spec) → ℝ≥0∞) (j : Shifts) (ω : AllWords) :
    Measurable fun ξ => mean (lastCoins ρ c σ t x j ω ξ) φ := by
  have := (continuous_boundAt ρ σ x j).measurable
  simp only [lastCoins, mean_bind]
  refine Proof.measurable_mean (fun _ => measurable_const) fun κ => ?_
  split_ifs
  · simp only [mean_keep]; fun_prop
  · exact measurable_const
theorem measurable_lastCoins (b : Option (Twist .spec)) (j : Shifts) (ω : AllWords) : Measurable fun ξ => lastCoins ρ c σ t x j ω ξ b := by
  simp only [← mean_ind_eq _ b]; exact measurable_mean_lastCoins ρ c σ t x _ j ω

theorem measurable_bound : Measurable (bound ρ c σ x) :=
  measurable_from_prod_countable_right fun j =>
    (continuous_boundAt ρ σ x j).measurable.comp (measurable_const_mul (‖padded ρ c σ x‖ * ‖dir x‖))

theorem integrable_bound : Integrable (fun y => exp (t * bound ρ c σ x y)) shape := by
  have := measurable_bound ρ c σ x
  have h (j : Shifts) := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (f := fun u => exp (t * boundAt ρ σ x j (‖padded ρ c σ x‖ * ‖dir x‖ * u))) (by have := continuous_boundAt ρ σ x j; fun_prop)
  choose C hC using h
  obtain ⟨D, hD⟩ := Finite.bddAbove_range C
  refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable D ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := Glaze.unif Shifts)).ae (projLaw_ae_bound 256 1 zero_le_one)] with y hy
  exact (hC y.1 y.2 (abs_le.1 hy)).trans (hD ⟨y.1, rfl⟩)

variable {ρ σ}
theorem key_ne_zero (hρ : ρ ∈ rows) (hσ : σ = 1 ∨ σ = -1) : padded ρ c σ x ≠ 0 := fun h => by
  have F := Prem.rowFacts hρ
  have s : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have z (i : Fin 257) : Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room ρ c).sqrt i = 0 := by
    have := congrArg (fun v : Vec 257 => v i) h
    simpa [padded, s, F.scale.ne'] using this
  have p (i : Fin 256) : polyMul (selfAdjoint x.κ) c i = 0 := by simpa only [Fin.snoc_castSucc] using z i.castSucc
  have l : (x.room ρ c).sqrt = 0 := by simpa only [Fin.snoc_last] using z (Fin.last 256)
  have b : ρ.b = 0 := by simpa [Entry.room, p, sq, Int.sqrt_eq] using l
  have := F.B.1
  rw [Row.B, b] at this
  norm_num at this

variable {c x}
theorem mass_eq (hk : padded ρ c σ x ≠ 0) : turnedMass ρ c σ t x = overall (padded ρ c σ x) (dir x) fun j _ => boundWeight ρ σ t x j := by
  have := measurable_bound ρ c σ x
  rw [← lintegral_drawn hk fun j _ => measurable_boundWeight ρ σ t x j, turnedMass,
    ← (measurePreserving_fst (ν := (stdGaussian (Vec 257)).prod (Measure.pi long))).lintegral_comp (by fun_prop)]
  rfl

theorem mass_mul (hk : padded ρ c σ x ≠ 0) (φ : Twist .spec → ℝ≥0∞) :
    turnedMass ρ c σ t x * ∑' w, turned ρ c σ t x (some w) * φ w = overall (padded ρ c σ x) (dir x) fun j ω ξ => ind (Stays ω) *
      mean (Common.unif Coins) fun κ => min (boundWeight ρ σ t x j ξ) (Qty.Honest.weigh t (utmost ρ c σ x (assemble ω κ j))) * φ (assemble ω κ j) := by
  have := isProbabilityMeasure_tilted (integrable_bound ρ c σ t x)
  have m3 {H : Shifts → AllWords → ℝ → ℝ≥0∞} (hH : ∀ j ω, Measurable (H j ω)) := measurable_three hH measurable_fst.fst
    (measurable_drawn (padded ρ c σ x) (dir x)) (measurable_fst.snd.const_mul (‖padded ρ c σ x‖ * ‖dir x‖))
  rw [tsum_some, turned_eq, Proof.mean_mix _ fun b => m3 (measurable_lastCoins ρ c σ t x b), turnedMass,
    lintegral_tilted_prod _ _ ((measurable_bound ρ c σ x).const_mul t) (integrable_bound ρ c σ t x) (m3 (measurable_mean_lastCoins ρ c σ t x _))]
  refine (lintegral_drawn hk (H := fun j ω ξ => boundWeight ρ σ t x j ξ * mean (lastCoins ρ c σ t x j ω ξ) fun o => o.elim 0 φ)
    fun j ω => (measurable_boundWeight ρ σ t x j).mul (measurable_mean_lastCoins ρ c σ t x _ j ω)).trans (congrArg _ ?_)
  funext j ω ξ
  rw [lastCoins, mean_bind, ← mean_mul, ← mean_mul]
  refine congrArg _ (funext fun κ => ?_)
  split_ifs with h
  · rw [mean_keep, ind_pos h, one_mul, Option.elim_none, mul_zero, add_zero, Option.elim_some, ← mul_assoc, mul_min, mul_one, min_comm,
      boundWeight, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Qty.Honest.weigh]
    congr 4; ring
  · rw [mean_pure', ind_neg h, Option.elim_none, mul_zero, zero_mul]

/-- On kept words the inner product with the computed matrix lies near the exact one. -/
theorem ae_near (k a : Vec 257) : ∀ᵐ g ∂Measure.pi long, Stays (wordsOf g) →
    |⟪k, Rotation.spec.mean (wordsOf g) a⟫ - ⟪k, spun a g⟫| ≤ 2.2 / 10 ^ 3 * (‖k‖ * ‖a‖) := by
  have u : ∀ᵐ g ∂Measure.pi long, ∀ t, Twist.InUnit (reals (g t)) := ae_all_iff.2 fun t =>
    (measurePreserving_eval long t).quasiMeasurePreserving.ae ((behind'.ae t).mono fun _ h => h.1)
  filter_upwards [u] with g hg h
  rw [← inner_sub_right, mul_left_comm]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (close (fun t => reals (g t)) (fun t => ⟨hg t, h t⟩) a) (norm_nonneg _))

theorem exp_le_min_add (u b : ℝ) :
    ENNReal.ofReal (exp u) ≤ min (.ofReal (exp b)) (.ofReal (exp u)) + .ofReal (exp b) * (.ofReal (exp (u - b)) - 1) := by
  rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel, mul_one]
  rcases le_total (ENNReal.ofReal (exp b)) (.ofReal (exp u)) with h | h
  · rw [min_eq_left h]; exact le_add_tsub
  · rw [min_eq_right h]; exact le_self_add

end Turned
open Turned in
theorem turns : Turns := fun ρ hρ c σ t x hσ t0 t1 hx => by
  have hk := key_ne_zero c x hρ hσ
  have s0 : stay ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le flat.1).ne'
  have s1 : stay ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top flat.2.1
  refine ⟨fun w => ?_, ?_⟩
  · have one (p : Twist .spec → ℝ≥0∞) : ∑' v, p v * ind (v = w) = p w := by
      rw [tsum_eq_single w fun v h => by rw [ind_neg h, mul_zero], ind_pos rfl, mul_one]
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul' ?_
    beta_reduce
    rw [← one fun v => turned ρ c σ t x (some v), mass_mul t hk, ← one fun v => Rotation.spec.twist v * Qty.Honest.weigh t (utmost ρ c σ x v)]
    simp only [mul_assoc]
    refine .trans ?_ (stay_mul (k := padded ρ c σ x) (a := dir x) fun v => Qty.Honest.weigh t (utmost ρ c σ x v) * ind (v = w)).ge
    exact mean_mono _ fun j _ => lintegral_mono fun g =>
      mul_le_mul_right (mean_mono _ fun κ _ => mul_le_mul_left (min_le_right ..) _) _
  · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl s0) (.inl s1), mul_comm, mul_add]
    have A := mass_mul t hk fun _ => 1
    simp only [mul_one] at A
    have B : turnedMass ρ c σ t x * 2⁻¹ ^ 215 = overall (padded ρ c σ x) (dir x) fun j _ ξ => boundWeight ρ σ t x j ξ * 2⁻¹ ^ 215 := by
      rw [mass_eq t hk, overall, overall, ← mean_mul_const]
      exact congrArg _ (funext fun j => (lintegral_mul_const' _ _ (by finiteness)).symm)
    rw [A, B]
    refine (stay_mul (k := padded ρ c σ x) (a := dir x) fun v => Qty.Honest.weigh t (utmost ρ c σ x v)).le.trans
      (overall_le (fun j _ => (measurable_boundWeight ρ σ t x j).mul_const _) fun j => ?_)
    filter_upwards [ae_near (padded ρ c σ x) (dir x)] with g hg
    by_cases h : Stays (wordsOf g)
    · rw [ind_pos h, one_mul, one_mul]
      refine le_trans ?_ (add_le_add_right (mul_le_mul_right (slips ρ hρ c σ t x hσ t0 t1 hx _ j _ (hg h)) _) _)
      rw [← mean_mul, ← mean_add]
      refine mean_mono _ fun κ _ => ?_
      rw [mul_sub]
      exact exp_le_min_add ..
    · rw [ind_neg h, zero_mul]; exact zero_le

end Glaze.Game.Heavy
