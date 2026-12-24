import Ml87.Glaze.Groups.Proof.Heavy.Close
import Ml87.Glaze.Centred.Game.Proof.Heavy.Turned
-- A copy of `Ml87.Glaze.Joined.Proof.Heavy.Turned` for keys on small groups.
/-! # One cheater's twist -/
noncomputable section
namespace Glaze.Game.Joined.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Game.Heavy (keep toward long Stays shape Under stay flat)
open Game.Heavy.Turned (AllWords wordsOf overall drawn measurable_drawn lintegral_drawn overall_le lintegral_stays mean_keep tsum_some lintegral_tilted_prod measurable_three ae_near exp_le_min_add)
abbrev Coins' := Fin 257 → Fin 257 → Fin (2 ^ 27)
variable {k a : Vec 257}

/-- A twist from its parts. -/
def assemble (ω : AllWords) (κ : Coins') (j : Shifts) : Twist .spec := (⟨ω, κ⟩, j)

instance : Countable (Twist .spec) :=
  Function.Surjective.countable (f := fun p : AllWords × Coins' × Shifts => assemble p.1 p.2.1 p.2.2) fun w =>
    ⟨(w.1.word, w.1.coins, w.2), rfl⟩

theorem stay_mul (φ : Twist .spec → ℝ≥0∞) : stay * mean (twisting .spec) φ =
    overall k a fun j ω _ => ind (Stays ω) * mean (Common.unif Coins') fun κ => φ (assemble ω κ j) := by
  simp only [overall, fun j => lintegral_stays fun ω => mean (Common.unif Coins') fun κ => φ (assemble ω κ j)]
  rw [mean_mul, mean_comm, twisting, mean_bind', turning, mean_bind']
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [mean_comm, mean_bind']
  refine congrArg _ (funext fun κ => ?_)
  simp only [mean_bind', mean_pure', assemble]

variable (L : Line) (c : Chal) (σ : ℤ) (t : ℝ) (x : Entry)
/-- The weight of the bound. -/
def boundWeight (j : Shifts) (ξ : ℝ) : ℝ≥0∞ := .ofReal (exp (t * boundAt L σ x j ξ))
/-- The coins of the rounding and the last coin. -/
def lastCoins (j : Shifts) (ω : AllWords) (ξ : ℝ) : PMF (Option (Twist .spec)) := (Common.unif Coins').bind fun κ =>
  if Stays ω then keep (t * (boundAt L σ x j ξ - utmost L c σ x (assemble ω κ j) * unit)) (assemble ω κ j) else pure none

theorem turned_eq : turned L c σ t x =
    mix ((shape.tilted fun y => t * bound L c σ x y).prod ((stdGaussian (Vec 257)).prod (Measure.pi long))) fun p =>
      lastCoins L c σ t x p.1.1 (drawn (padded L c σ x) (dir x) p) (‖padded L c σ x‖ * ‖dir x‖ * p.1.2) := rfl

theorem continuous_boundAt (j : Shifts) : Continuous (boundAt L σ x j) := by
  unfold boundAt; fun_prop
theorem measurable_boundWeight (j : Shifts) : Measurable (boundWeight L σ t x j) := by
  have := (continuous_boundAt L σ x j).measurable
  unfold boundWeight; fun_prop

theorem measurable_mean_lastCoins (φ : Option (Twist .spec) → ℝ≥0∞) (j : Shifts) (ω : AllWords) :
    Measurable fun ξ => mean (lastCoins L c σ t x j ω ξ) φ := by
  have := (continuous_boundAt L σ x j).measurable
  simp only [lastCoins, mean_bind]
  refine Proof.measurable_mean (fun _ => measurable_const) fun κ => ?_
  split_ifs
  · simp only [mean_keep]; fun_prop
  · exact measurable_const
theorem measurable_lastCoins (b : Option (Twist .spec)) (j : Shifts) (ω : AllWords) : Measurable fun ξ => lastCoins L c σ t x j ω ξ b := by
  simp only [← mean_ind_eq _ b]; exact measurable_mean_lastCoins L c σ t x _ j ω

theorem measurable_bound : Measurable (bound L c σ x) :=
  measurable_from_prod_countable_right fun j =>
    (continuous_boundAt L σ x j).measurable.comp (measurable_const_mul (‖padded L c σ x‖ * ‖dir x‖))

theorem integrable_bound : Integrable (fun y => exp (t * bound L c σ x y)) shape := by
  have := measurable_bound L c σ x
  have h (j : Shifts) := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (f := fun u => exp (t * boundAt L σ x j (‖padded L c σ x‖ * ‖dir x‖ * u))) (by have := continuous_boundAt L σ x j; fun_prop)
  choose C hC using h
  obtain ⟨D, hD⟩ := Finite.bddAbove_range C
  refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable D ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := Glaze.unif Shifts)).ae (projLaw_ae_bound 256 1 zero_le_one)] with y hy
  exact (hC y.1 y.2 (abs_le.1 hy)).trans (hD ⟨y.1, rfl⟩)

variable {L σ}
theorem key_ne_zero (hL : L ∈ lines) (hσ : σ = 1 ∨ σ = -1) : padded L c σ x ≠ 0 := fun h => by
  have F := Rip.lineFacts hL
  have s : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have z (i : Fin 257) : Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room L c).sqrt i = 0 := by
    have := congrArg (fun v : Vec 257 => v i) h
    simpa [padded, s, F.scale.ne'] using this
  have p (i : Fin 256) : polyMul (selfAdjoint x.κ) c i = 0 := by simpa only [Fin.snoc_castSucc] using z i.castSucc
  have l : (x.room L c).sqrt = 0 := by simpa only [Fin.snoc_last] using z (Fin.last 256)
  have b : L.b = 0 := by simpa [Entry.room, p, sq, Int.sqrt_eq] using l
  have := F.B.1
  rw [Line.B, b] at this
  norm_num at this

variable {c x}
theorem mass_eq (hk : padded L c σ x ≠ 0) : turnedMass L c σ t x = overall (padded L c σ x) (dir x) fun j _ => boundWeight L σ t x j := by
  have := measurable_bound L c σ x
  rw [← lintegral_drawn hk fun j _ => measurable_boundWeight L σ t x j, turnedMass,
    ← (measurePreserving_fst (ν := (stdGaussian (Vec 257)).prod (Measure.pi long))).lintegral_comp (by fun_prop)]
  rfl

theorem mass_mul (hk : padded L c σ x ≠ 0) (φ : Twist .spec → ℝ≥0∞) :
    turnedMass L c σ t x * ∑' w, turned L c σ t x (some w) * φ w = overall (padded L c σ x) (dir x) fun j ω ξ => ind (Stays ω) *
      mean (Common.unif Coins') fun κ => min (boundWeight L σ t x j ξ) (Qty.Honest.weigh t (utmost L c σ x (assemble ω κ j))) * φ (assemble ω κ j) := by
  have := isProbabilityMeasure_tilted (integrable_bound L c σ t x)
  have m3 {H : Shifts → AllWords → ℝ → ℝ≥0∞} (hH : ∀ j ω, Measurable (H j ω)) := measurable_three hH measurable_fst.fst
    (measurable_drawn (padded L c σ x) (dir x)) (measurable_fst.snd.const_mul (‖padded L c σ x‖ * ‖dir x‖))
  rw [tsum_some, turned_eq, Proof.mean_mix _ fun b => m3 (measurable_lastCoins L c σ t x b), turnedMass,
    lintegral_tilted_prod _ _ ((measurable_bound L c σ x).const_mul t) (integrable_bound L c σ t x) (m3 (measurable_mean_lastCoins L c σ t x _))]
  refine (lintegral_drawn hk (H := fun j ω ξ => boundWeight L σ t x j ξ * mean (lastCoins L c σ t x j ω ξ) fun o => o.elim 0 φ)
    fun j ω => (measurable_boundWeight L σ t x j).mul (measurable_mean_lastCoins L c σ t x _ j ω)).trans (congrArg _ ?_)
  funext j ω ξ
  rw [lastCoins, mean_bind, ← mean_mul, ← mean_mul]
  refine congrArg _ (funext fun κ => ?_)
  split_ifs with h
  · rw [mean_keep, ind_pos h, one_mul, Option.elim_none, mul_zero, add_zero, Option.elim_some, ← mul_assoc, mul_min, mul_one, min_comm,
      boundWeight, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Qty.Honest.weigh]
    congr 4; ring
  · rw [mean_pure', ind_neg h, Option.elim_none, mul_zero, zero_mul]

omit t in
theorem turns (hL : L ∈ lines) {t : ℝ} (hσ : σ = 1 ∨ σ = -1) (t0 : 0 ≤ t) (t1 : t ≤ 110) (hx : Sized L c x) :
    Under (turned L c σ t x) (turnedMass L c σ t x / stay) (fun w => twisting .spec w * Qty.Honest.weigh t (utmost L c σ x w)) (2⁻¹ ^ 215) := by
  have hk := key_ne_zero c x hL hσ
  have s0 : stay ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le flat.1).ne'
  have s1 : stay ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top flat.2.1
  refine ⟨fun w => ?_, ?_⟩
  · have one (p : Twist .spec → ℝ≥0∞) : ∑' v, p v * ind (v = w) = p w := by
      rw [tsum_eq_single w fun v h => by rw [ind_neg h, mul_zero], ind_pos rfl, mul_one]
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
    refine ENNReal.div_le_of_le_mul' ?_
    beta_reduce
    rw [← one fun v => turned L c σ t x (some v), mass_mul t hk, ← one fun v => (twisting .spec) v * Qty.Honest.weigh t (utmost L c σ x v)]
    simp only [mul_assoc]
    refine .trans ?_ (stay_mul (k := padded L c σ x) (a := dir x) fun v => Qty.Honest.weigh t (utmost L c σ x v) * ind (v = w)).ge
    exact mean_mono _ fun j _ => lintegral_mono fun g =>
      mul_le_mul_right (mean_mono _ fun κ _ => mul_le_mul_left (min_le_right ..) _) _
  · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl s0) (.inl s1), mul_comm, mul_add]
    have A := mass_mul t hk fun _ => 1
    simp only [mul_one] at A
    have B : turnedMass L c σ t x * 2⁻¹ ^ 215 = overall (padded L c σ x) (dir x) fun j _ ξ => boundWeight L σ t x j ξ * 2⁻¹ ^ 215 := by
      rw [mass_eq t hk, overall, overall, ← mean_mul_const]
      exact congrArg _ (funext fun j => (lintegral_mul_const' _ _ (by finiteness)).symm)
    rw [A, B]
    refine (stay_mul (k := padded L c σ x) (a := dir x) fun v => Qty.Honest.weigh t (utmost L c σ x v)).le.trans
      (overall_le (fun j _ => (measurable_boundWeight L σ t x j).mul_const _) fun j => ?_)
    filter_upwards [ae_near (padded L c σ x) (dir x)] with g hg
    by_cases h : Stays (wordsOf g)
    · rw [ind_pos h, one_mul, one_mul]
      refine le_trans ?_ (add_le_add_right (mul_le_mul_right (slips hL c hσ t0 t1 hx _ j _ (hg h)) _) _)
      rw [← mean_mul, ← mean_add]
      refine mean_mono _ fun κ _ => ?_
      rw [mul_sub]
      exact exp_le_min_add ..
    · rw [ind_neg h, zero_mul]; exact zero_le

end Glaze.Game.Joined.Heavy
