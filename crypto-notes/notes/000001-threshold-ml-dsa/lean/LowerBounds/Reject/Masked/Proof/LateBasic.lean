import LowerBounds.Reject.Masked.Proof.Defs
/-! # The later levels: sums over levels, measurable maps and the directions -/
noncomputable section
namespace LowerBounds.Reject.Masked.Late
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

/-- The sum of the terms from level `n` on. -/
def from' {V : Type} [AddCommMonoid V] {L : ℕ} (x : Fin (L + 1) → V) (n : ℕ) : V := ∑ r with n ≤ r.val, x r

section
variable {V : Type} [AddCommMonoid V] {L : ℕ} (x : Fin (L + 1) → V)

theorem from_step (r : Fin (L + 1)) : from' x r = x r + from' x (r + 1) := by
  unfold from'
  rw [← sum_insert (by simp)]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem from_end : from' x (L + 1) = 0 := sum_eq_zero fun r hr => by
  have := r.2
  simp only [mem_filter, mem_univ, true_and] at hr
  omega

theorem from_one : from' x 1 = ∑ r with r ≠ 0, x r := by
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero]
  omega

end

theorem telescope {L : ℕ} (G : ℕ → ℝ) : ∑ r : Fin (L + 1) with r ≠ 0, (G r - G (r + 1)) = G 1 - G (L + 1) := by
  rw [sum_filter, Fin.sum_univ_succ]
  simp only [ne_eq, not_true_eq_false, if_false, zero_add, Fin.succ_ne_zero, not_false_eq_true, if_true, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G (i + 1 + 1)) L, sum_range_sub' (fun i => G (i + 1)) L]

theorem from_nonneg {L : ℕ} {θ : Fin (L + 1) → ℝ} (h : ∀ r, 0 ≤ θ r) (n : ℕ) : 0 ≤ from' θ n := sum_nonneg fun r _ => h r

theorem from_le {L : ℕ} {θ : Fin (L + 1) → ℝ} (h : ∀ r, 0 ≤ θ r) (h1 : ∑ r, θ r = 1) {r : Fin (L + 1)} (hr : r ≠ 0) :
    from' θ r ≤ 1 - θ 0 := by
  have e : from' θ 1 = 1 - θ 0 := by
    have := from_step θ 0
    rw [show from' θ ((0 : Fin (L + 1)) : ℕ) = ∑ r, θ r by simp [from'], h1] at this
    simp only [Fin.val_zero, zero_add] at this
    linarith
  rw [← e]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => h i
  simp only [mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero] at hi hr ⊢
  omega

theorem from_late {L : ℕ} {θ : Fin (L + 1) → ℝ} (h1 : ∑ r, θ r = 1) : from' θ 1 = 1 - θ 0 := by
  have := from_step θ 0
  rw [show from' θ ((0 : Fin (L + 1)) : ℕ) = ∑ r, θ r by simp [from'], h1] at this
  simp only [Fin.val_zero, zero_add] at this
  linarith

theorem tail_pos (K : ℝ) : 0 < tail K := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

theorem measurable_tail : Measurable tail :=
  Antitone.measurable fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)

theorem cut_nonneg (K t x : ℝ) : 0 ≤ cut K t x := div_nonneg measureReal_nonneg measureReal_nonneg

theorem cut_le (K t x : ℝ) : cut K t x ≤ 1 / tail K := div_le_div_of_nonneg_right measureReal_le_one (tail_pos K).le

theorem cut_zero (K : ℝ) : cut K 0 0 = 1 := by simp [cut, (tail_pos K).ne']

theorem measurable_cut (K t : ℝ) : Measurable (cut K t) := by
  unfold cut
  exact (measurable_tail.comp (by fun_prop)).div_const _

theorem comp₂ {A B C X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace X]
    (f : A → B → C) (hf : Measurable fun p : A × B => f p.1 p.2) {a : X → A} {b : X → B} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun x => f (a x) (b x) := hf.comp (ha.prodMk hb)

theorem comp₃ {A B C E X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    [MeasurableSpace X] (f : A → B → C → E) (hf : Measurable fun p : A × B × C => f p.1 p.2.1 p.2.2) {a : X → A}
    {b : X → B} {c : X → C} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => f (a x) (b x) (c x) := hf.comp (ha.prodMk (hb.prodMk hc))

variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j : ℝ}

theorem score_mem (d : D) (r : Fin (L + 1)) (z : Euc β) : F.score d r z ∈ F.P r := (F.P r).starProjection_apply_mem _

theorem dir_mem (d : D) (z : Euc β) (r : Fin (L + 1)) : F.dir θ d z r ∈ F.P r := (F.P r).smul_mem _ (score_mem d r z)

theorem measurable_score (h : F.Sound θ Γ b2 l j) (r : Fin (L + 1)) : Measurable fun p : D × Euc β => F.score p.1 r p.2 :=
  (F.P r).starProjection.continuous.measurable.comp h.2.1

theorem measurable_dir (h : F.Sound θ Γ b2 l j) (r : Fin (L + 1)) : Measurable fun p : D × Euc β => F.dir θ p.1 p.2 r :=
  ((measurable_const.div (measurable_score h r).norm).neg).smul (measurable_score h r)

theorem measurable_ratio (h : F.Sound θ Γ b2 l j) :
    Measurable fun p : D × Euc β × Euc α => ratio (F.B p.1) p.2.1 p.2.2 := by
  have h1 : Measurable fun p : D × Euc β × Euc α => F.B p.1 p.2.1 :=
    comp₂ (fun d z => F.B d z) h.2.1 measurable_fst measurable_snd.fst
  have h2 : Measurable fun p : D × Euc β × Euc α => (F.B p.1).adjoint p.2.2 :=
    comp₂ (fun d g => (F.B d).adjoint g) h.2.2.1 measurable_fst measurable_snd.snd
  unfold ratio
  exact ((h1.inner measurable_snd.snd).sub ((h2.norm.pow_const 2).div_const 2)).exp

theorem measurable_dens (h : F.Sound θ Γ b2 l j) : Measurable fun p : D × Euc β × Euc α => F.dens p.1 p.2.1 p.2.2 := by
  have h2 : Measurable fun p : D × Euc β × Euc α => (F.B p.1).adjoint p.2.2 :=
    comp₂ (fun d g => (F.B d).adjoint g) h.2.2.1 measurable_fst measurable_snd.snd
  unfold Frame.dens
  exact (comp₃ F.acc h.2.2.2.1 measurable_fst measurable_snd.snd
    (measurable_snd.fst.sub h2)).coe_nnreal_real.mul (measurable_ratio h)

theorem dens_nonneg (d : D) (z : Euc β) (g : Euc α) : 0 ≤ F.dens d z g := mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le

theorem dens_le (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) (g : Euc α) : F.dens d z g ≤ ratio (F.B d) z g :=
  mul_le_of_le_one_left (exp_pos _).le (by exact_mod_cast h.2.2.2.2.1 d g _)

/-- The chance of a pass is the mass of the density. -/
theorem pass_eq (h : F.Sound θ Γ b2 l j) :
    F.pass = ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal (F.dens d z g) ∂normal α ∂normal β ∂F.data := by
  refine lintegral_congr fun d => ?_
  have hm : Measurable fun p : Euc β × Euc α => ENNReal.ofReal (F.dens d p.1 p.2) :=
    (comp₃ F.dens (measurable_dens h) measurable_const measurable_fst measurable_snd).ennreal_ofReal
  rw [lintegral_lintegral_swap (f := fun z g => ENNReal.ofReal (F.dens d z g)) hm.aemeasurable]
  refine lintegral_congr fun g => ?_
  have ha : Measurable fun z : Euc β => (F.acc d g (z - (F.B d).adjoint g) : ℝ≥0∞) :=
    (comp₃ F.acc h.2.2.2.1 measurable_const measurable_const (measurable_id.sub_const _)).coe_nnreal_ennreal
  have := lintegral_shift ((F.B d).adjoint g) ha
  simp only [add_sub_cancel_right] at this
  rw [this]
  refine lintegral_congr fun z => ?_
  rw [Frame.dens, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm, ratio,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

theorem pass_le_one (h : F.Sound θ Γ b2 l j) : F.pass ≤ 1 := by
  have := h.1
  refine (lintegral_mono fun d => lintegral_mono fun g => lintegral_mono (g := fun _ => 1) fun y => ?_).trans (by simp)
  exact ENNReal.coe_le_one_iff.2 (h.2.2.2.2.1 d g y)

/-- No part of `B z` on a level of positive share vanishes. -/
def Good (F : Frame α β ι D T L) (θ : Fin (L + 1) → ℝ) (d : D) (z : Euc β) : Prop := ∀ r, 0 < θ r → F.score d r z ≠ 0

theorem ae_good (h : F.Sound θ Γ b2 l j) (hj : 0 < j) (d : D) : ∀ᵐ z ∂normal β, Good F θ d z := by
  refine ae_all_iff.2 fun r => ?_
  by_cases hr : 0 < θ r
  · have hm : Measurable fun z => ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j) :=
      ((((F.score d r).continuous.measurable.norm.pow_const 2).div_const _).ennreal_ofReal).pow_const _
    filter_upwards [ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.2.2.2.2.2.2.2.2.2.2.2.2.2 d r hr))]
      with z hz _ h0
    simp [h0, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hj)] at hz
  · exact ae_of_all _ fun z h' => absurd h' hr

theorem measurableSet_good (h : F.Sound θ Γ b2 l j) : MeasurableSet {p : D × Euc β | Good F θ p.1 p.2} := by
  simp only [Good, Set.ofPred_forall]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    (measurable_score h r (measurableSet_singleton 0)).compl

theorem norm_dir (h : F.Sound θ Γ b2 l j) {d : D} {z : Euc β} (hg : Good F θ d z) (r : Fin (L + 1)) :
    ‖F.dir θ d z r‖ ^ 2 = θ r := by
  rcases (h.2.2.2.2.2.2.2.1 r).eq_or_lt with h0 | h0
  · simp [Frame.dir, ← h0]
  · have := norm_ne_zero_iff.2 (hg r h0)
    rw [Frame.dir, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt h0.le]
    field_simp

theorem norm_sq_sum {s : Finset (Fin (L + 1))} (h : Pairwise fun r r' => F.P r ⟂ F.P r') {x : Fin (L + 1) → Euc α}
    (hx : ∀ r, x r ∈ F.P r) : ‖∑ r ∈ s, x r‖ ^ 2 = ∑ r ∈ s, ‖x r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun r hr => ?_
  rw [inner_sum, sum_eq_single_of_mem r hr fun r' _ hr' => (h hr'.symm).inner_eq (hx r) (hx r'), real_inner_self_eq_norm_sq]

theorem norm_from (h : F.Sound θ Γ b2 l j) {d : D} {z : Euc β} (hg : Good F θ d z) (n : ℕ) :
    ‖from' (F.dir θ d z) n‖ ^ 2 = from' θ n := by
  rw [from', norm_sq_sum h.2.2.2.2.2.1 (dir_mem d z)]
  exact sum_congr rfl fun r _ => norm_dir h hg r

theorem inner_from {U : Submodule ℝ (Euc α)} {r : Fin (L + 1)} (hU : ∀ r', r < r' → U ⟂ F.P r') {e : Euc α} (he : e ∈ U)
    (d : D) (z : Euc β) : ⟪e, from' (F.dir θ d z) (r + 1)⟫_ℝ = 0 := by
  rw [from', inner_sum]
  refine sum_eq_zero fun r' hr' => (hU r' ?_).inner_eq he (dir_mem d z r')
  simp only [mem_filter, mem_univ, true_and] at hr'
  exact Fin.lt_def.2 hr'

theorem frob_eq (h : F.Sound θ Γ b2 l j) (d : D) : frob (F.B d) = b2 := by
  have e : ∀ z, ‖F.B d z‖ ^ 2 = ∑ r, ‖F.score d r z‖ ^ 2 := fun z => by
    rw [h.2.2.2.2.2.2.1 d z, norm_sq_sum h.2.2.2.2.2.1 fun r => score_mem d r z]
  simp only [frob, e]
  rw [sum_comm]
  have := h.2.2.2.2.2.2.2.2.2.2.2.1 d
  simp only [frob] at this
  simp only [this, ← sum_mul, h.2.2.2.2.2.2.2.2.1, one_mul]

end LowerBounds.Reject.Masked.Late
