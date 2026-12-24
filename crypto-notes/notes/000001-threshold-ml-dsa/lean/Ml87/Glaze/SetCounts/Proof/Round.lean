import Ml87.Glaze.SetCounts.Proof.Account
import Ml87.Glaze.JointTest.Proof.NonceMix
-- A copy of `Glaze.SetCounts.Proof.Round` at the constants of ML-DSA-87.
/-! # One loop, and one release -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Common.Gauss Flurry.Bridged Finset Function Classical Real Matrix MeasureTheory ProbabilityTheory
open JointTest (Chal mix)
open JointTest.Proof (mix_apply mean_mix)
open Glaze.Game.Joined.Counted (power)
open scoped ENNReal
variable {n : ℕ} {W Y : Type} [AddCommGroup W] [Fintype W] (F : Frame n W) (B : Block n W Y) (x : Attempt n W Y) (ct : Chal → W)

theorem measurable_wt (v : Vec n ℝ) (z : Vec n ℤ) : Measurable fun h : Space n => wt v h z := measurable_weight v fun i => z i
theorem measurable_around {v : Vec n ℝ} (hv : ∀ i, 0 < v i) (z : Vec n ℤ) : Measurable fun h : Space n => around v h z := by
  simp only [around_apply hv]; exact (measurable_wt v z).mul (Measurable.tsum fun z => measurable_wt v z).inv
namespace Block
/-- The law of the centre, the variances of the integer draw, and its law. -/
def centre (V : Space n) : Measure (Space n) := N (onto (B.lift F x) V - WithLp.toLp 2 (B.shift x)) (diagonal (B.t • B.part F) - B.lift F x * (B.e • times x.c)ᵀ)
instance (V) : IsProbabilityMeasure (centre F B x V) := by unfold centre; infer_instance
def fine : Vec n ℝ := B.t • (B.cov - B.part F)
def drawn (V : Space n) : PMF (Vec n ℤ) := mix (centre F B x V) fun h => around (fine F B) h
/-- The weight of a vector, as a mean over the centre. -/
def soft (V : Space n) (z : Vec n ℤ) : ℝ≥0∞ := ∫⁻ h, wt (fine F B) h z ∂centre F B x V
/-- The weight that the proof gives the kept vector of an attempt with the last image w. -/
def ω (w : W) (V : Space n) (z : Vec n ℤ) : ℝ≥0∞ := es F ^ B.t * (many W * (lo F)⁻¹ * (ind (B.last F x ct z = w) * soft F B x V z))
theorem measurable_centre {X : Type} [MeasurableSpace X] {V : X → Space n} (hV : Measurable V) {G : Space n → ℝ≥0∞} (hG : Measurable G) : Measurable fun a => ∫⁻ h, G h ∂centre F B x (V a) :=
  measurable_normal ((((continuous_app (B.lift F x)).measurable).comp hV).sub_const _) _ (G := fun p => G p.1) (hG.comp measurable_fst)
theorem measurable_soft (z) : Measurable (soft F B x · z) := measurable_centre F B x measurable_id (measurable_wt _ z)
theorem measurable_ω (w z) : Measurable (ω F B x ct w · z) := (((measurable_soft F B x z).const_mul _).const_mul _).const_mul _
theorem mean_round (V) (φ : Vec n ℤ × Y → ℝ≥0∞) : mean (B.round F x V) φ = mean (drawn F B x V) fun z => mean x.values fun y => φ (z, y) := by
  simp only [round, mean_bind', mean_pure']; rfl
end Block
theorem mean_plain (φ : W × Y → ℝ≥0∞) : mean x.plain φ = (∑ w, mean x.values fun y => φ (w, y)) / many W := by
  simp only [Attempt.plain, mean_bind', mean_pure', mean_unif]

variable {F B} (fit : F.Fits) (even : F.Even) (fine : F.floor ≤ B.fine F)
include fit even fine
open Block
omit even in
theorem drawn_apply (V z) : drawn F B x V z = ∫⁻ h, around (B.fine F) h z ∂centre F B x V := mix_apply _ (measurable_around (pos_of fit fine)) z
theorem soft_le (V z) : soft F B x V z ≤ hi F * drawn F B x V z := by
  rw [drawn_apply x fit fine, ← lintegral_const_mul' _ _ hi_top]
  refine lintegral_mono fun h => ?_
  have t := total_band even fine h
  have h0 : hi F ≠ 0 := fun e => lo_ne fit (by simpa [e] using t.1.trans t.2)
  rw [around_apply (pos_of fit fine), mul_left_comm]
  exact le_mul_of_one_le_right' (le_trans (ENNReal.mul_inv_cancel h0 hi_top).ge (mul_le_mul_right (ENNReal.inv_le_inv.2 t.2) _))
omit fit in
theorem soft_band (V w) : let y := many W * ∑' z, ind (B.last F x ct z = w) * soft F B x V z; lo F ≤ y ∧ y ≤ hi F := by
  intro y
  have e : y = ∫⁻ h, many W * mass F (B.fine F) h (ct x.c + (w + ∑ i ∈ Ico 1 B.t, x.images i)) ∂centre F B x V := by
    rw [lintegral_const_mul' _ _ many_top]
    simp only [y, mass, soft, last_iff, ← lintegral_const_mul' _ _ (ind_ne_top _)]
    rw [← lintegral_tsum fun z => ((measurable_wt _ z).const_mul _).aemeasurable]
    simp only [ind, ite_mul, one_mul, zero_mul]
  rw [e]
  exact ⟨le_trans (by simp) (lintegral_mono fun h => (band even fine h _).1), le_trans (lintegral_mono fun h => (band even fine h _).2) (by simp)⟩
theorem ω_band (w V) : 1 ≤ ∑' z, ω F B x ct w V z ∧ ∑' z, ω F B x ct w V z ≤ es F ^ B.t * ((lo F)⁻¹ * hi F) := by
  obtain ⟨a, b⟩ := soft_band x ct even fine V w
  simp only [ω, ENNReal.tsum_mul_left, mul_comm (many W) (lo F)⁻¹, mul_assoc]
  exact ⟨one_le_mul (one_le_pow₀ (one_le_es fit)) (le_trans (ENNReal.inv_mul_cancel (lo_ne fit) lo_top).ge (mul_le_mul_right a _)), by gcongr⟩
theorem last_band (V w) : let y := many W * mean (drawn F B x V) fun z => ind (B.last F x ct z = w); y ≤ es F ∧ 1 ≤ es F * y := by
  intro y
  have e : y = ∫⁻ h, many W * mean (around (B.fine F) h) (fun z => ind (F.image z = ct x.c + (w + ∑ i ∈ Ico 1 B.t, x.images i))) ∂centre F B x V := by
    simp only [y, drawn, last_iff]
    rw [mean_mix _ (measurable_around (pos_of fit fine)), lintegral_const_mul' _ _ many_top]
  rw [e, ← lintegral_const_mul' _ _ es_top]
  exact ⟨le_trans (lintegral_mono fun h => (image_band fit even fine h _).1) (by simp), le_trans (by simp) (lintegral_mono fun h => (image_band fit even fine h _).2)⟩
theorem stops_band (V) : let P₀ := x.plain.toOuterMeasure {r | x.stop r.1 r.2}; let P := (B.round F x V).toOuterMeasure {r | x.stop (B.last F x ct r.1) r.2}
    P ≤ es F * P₀ ∧ P₀ ≤ es F * P := by
  intro P₀ P
  let q (w : W) := mean x.values fun y => ind (x.stop w y)
  have a : many W * P₀ = ∑ w, q w := by simp only [P₀, ← mean_ind, mean_plain, ENNReal.mul_div_cancel many_ne many_top, q]
  have b : many W * P = ∑ w, (many W * mean (drawn F B x V) fun z => ind (B.last F x ct z = w)) * q w := by
    simp only [P, ← mean_ind, mean_round, mul_assoc, ← mul_sum, ← mean_mul_const, ← mean_sum]
    refine congrArg _ (mean_congr _ fun z _ => ?_)
    rw [sum_eq_single (B.last F x ct z) (fun w _ ne => by rw [ind_neg ne.symm, zero_mul]) (by simp), ind_pos rfl, one_mul]
  rw [← ENNReal.mul_le_mul_iff_right (many_ne (W := W)) many_top, ← ENNReal.mul_le_mul_iff_right (b := P₀) (many_ne (W := W)) many_top, mul_left_comm, mul_left_comm _ (es F), a, b, mul_sum, mul_sum]
  refine ⟨sum_le_sum fun w _ => mul_le_mul_left (last_band x ct fit even fine V w).1 _, sum_le_sum fun w _ => ?_⟩
  rw [← mul_assoc]; exact le_mul_of_one_le_left' (last_band x ct fit even fine V w).2
variable {x} (can : x.plain.toOuterMeasure {r | x.stop r.1 r.2} ≠ 0)
include can
/-- The kept round against a uniform image with the weights of the proof. -/
theorem kept_ge (V) (G : W × Y → Vec n ℤ → ℝ≥0∞) : mean (given x.plain fun r => x.stop r.1 r.2) (fun r => ∑' z, ω F B x ct r.1 V z * G r z) ≤
    es F ^ (B.t + 2) * mean (given (B.round F x V) fun r => x.stop (B.last F x ct r.1) r.2) fun r => G (B.last F x ct r.1, r.2) r.1 := by
  have top : x.plain.toOuterMeasure {r | x.stop r.1 r.2} ≠ ⊤ := by rw [← mean_ind]; exact mean_ind_ne_top _ _
  let H (z : Vec n ℤ) (y : Y) := if x.stop (B.last F x ct z) y then G (B.last F x ct z, y) z else 0
  have one (y : Y) : ∑ w, (if x.stop w y then ∑' z, ω F B x ct w V z * G (w, y) z else 0) = many W * (es F ^ B.t * (lo F)⁻¹ * ∑' z, soft F B x V z * H z y) := by
    have e (w : W) : (if x.stop w y then ∑' z, ω F B x ct w V z * G (w, y) z else 0) = ∑' z, if B.last F x ct z = w then many W * (es F ^ B.t * (lo F)⁻¹ * (soft F B x V z * H z y)) else 0 := by
      by_cases s : x.stop w y
      · rw [if_pos s]
        refine tsum_congr fun z => ?_
        split_ifs with c
        · simp only [ω, H, c, s, ind_pos, if_true]; ring
        · simp [ω, ind_neg c]
      · rw [if_neg s, eq_comm, ENNReal.tsum_eq_zero]
        intro z; split_ifs with c <;> simp [H, *]
    simp only [e]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by simp
  rw [← ENNReal.mul_le_mul_iff_right can top, mul_mean_given, mean_plain, ← mean_sum]
  simp only [one, mean_mul]
  rw [mul_div_assoc, mul_comm (many W), ENNReal.div_mul_cancel many_ne many_top, mul_left_comm, pow_add, mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  have a : (mean x.values fun y => ∑' z, soft F B x V z * H z y) ≤ hi F * mean (B.round F x V) fun r => H r.1 r.2 := by
    rw [mean_round, mean_comm, ← mean_mul]
    refine mean_mono _ fun y _ => ?_
    rw [mean, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun z => by rw [← mul_assoc]; exact mul_le_mul_left (soft_le x fit even fine V z) _
  refine (mul_le_mul_right a _).trans ?_
  rw [← mul_assoc, mul_comm _ (hi F), ← div_eq_mul_inv, ← es_eq fit, pow_two, mul_assoc, ← mul_assoc (es F) _ (mean _ _)]
  exact mul_le_mul_right ((mul_mean_given _ (fun r : Vec n ℤ × Y => x.stop (B.last F x ct r.1) r.2) fun r => G (B.last F x ct r.1, r.2) r.1).ge.trans
    (mul_le_mul_left (stops_band x ct fit even fine V).1 _)) _
variable [Countable Y]
omit even can in
theorem measurable_kept {X : Type} [MeasurableSpace X] {V : X → Space n} (hV : Measurable V) {φ : X → Vec n ℤ × Y → ℝ≥0∞} (hφ : ∀ r, Measurable (φ · r)) :
    Measurable fun a => mean (given (B.round F x (V a)) fun r => x.stop (B.last F x ct r.1) r.2) (φ a) := by
  have d (z) : Measurable fun a => drawn F B x (V a) z := by
    simp only [drawn_apply x fit fine]; exact measurable_centre F B x hV (measurable_around (pos_of fit fine) z)
  have m (ψ : Vec n ℤ × Y → ℝ≥0∞) : Measurable fun a => mean (B.round F x (V a)) ψ := by
    simp only [mean_round]; exact JointTest.Proof.measurable_mean d fun _ => measurable_const
  have pt (r) : Measurable fun a => B.round F x (V a) r := by simp only [← mean_ind_eq]; exact m _
  refine JointTest.Proof.measurable_mean (fun r => ?_) hφ
  have e : (fun a => (given (B.round F x (V a)) fun r => x.stop (B.last F x ct r.1) r.2) r) = fun a =>
      if mean (B.round F x (V a)) (fun r => ind (x.stop (B.last F x ct r.1) r.2)) = 0 then B.round F x (V a) r else
        (if x.stop (B.last F x ct r.1) r.2 then B.round F x (V a) r else 0) * (mean (B.round F x (V a)) (fun r => ind (x.stop (B.last F x ct r.1) r.2)))⁻¹ := by
    funext a
    rw [mean_ind]
    split_ifs with h k
    · rw [given_of_null h]
    · rw [given_apply h, if_pos k]
    · rw [given_apply h, if_neg k]
  rw [e]
  refine Measurable.ite ((m _) (measurableSet_singleton 0)) (pt r) (Measurable.mul ?_ (m _).inv)
  split_ifs
  · exact pt r
  · exact measurable_const
omit even fine can in
/-- The release: an identity of densities, read at an integer vector. -/
theorem seen_release (h : Fine F B) (hc : ∀ j, power x.c j ≤ F.peak) (s : Vec n ℝ) (z : Vec n ℤ) {G : Space n → ℝ≥0∞} (hG : Measurable G) :
    let a := diagonal (B.slot F); let a' := a - B.back x * (B.e • times x.c); let s' : Space n := WithLp.toLp 2 s
    ∫⁻ u, soft F B x u z * G (u - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i)) ∂N (app a s') a =
      wt (B.t • B.cov) (B.e • scale x.c s - B.shift x) z * ∫⁻ u, G u ∂N (app a' s') a' := by
  intro a a' s'
  by_cases e : B.e = 0
  · have p : B.part F = 0 := funext fun i => if_pos e
    have z0 : (diagonal 0 : Square n) = 0 := diagonal_zero
    have c (u) : soft F B x u z = wt (B.t • B.cov) (-B.shift x) z := by
      simp only [soft, centre, lift, e, p, zero_smul, smul_zero, Matrix.zero_mul, sub_zero, z0, Block.fine]
      rw [lintegral_still _ (measurable_wt _ z)]; simp [onto]
    simp only [a, a', c, back, e, zero_smul, transpose_zero, Matrix.zero_mul, sub_zero, zero_sub]
    rw [lintegral_const_mul' _ _ (wt_ne _ _ _)]; simp [onto]
  have pos := h.slot_pos fit e
  have inv : a⁻¹ = diagonal (B.slot F)⁻¹ := Matrix.inv_eq_left_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => inv_mul_cancel₀ (pos i).ne'))
  have part (i) : (B.t • B.part F) i = B.t * F.η * F.least i.divNat := by simp only [Pi.smul_apply, nsmul_eq_mul, Block.part, if_neg e, mul_assoc]
  have := seen (PosDef.diagonal pos) (B.e • times x.c) (D := B.t • B.part F) (v := B.t • B.cov)
    (fun i => by rw [part]; exact mul_pos (mul_pos (h.t_pos fit) (eta_pos fit)) (fit.2.2.2.2.1 _))
    (fun i => by
      simp only [Pi.smul_apply, nsmul_eq_mul, cov]
      refine mul_lt_mul_of_pos_left ?_ (h.t_pos fit)
      nlinarith [h.part_le fit i, h.narrow_pos fit i, fit.2.2.2.2.2.2.2.2.2.2.1])
    (h.covers fit hc (.inr fun i => (part i).ge)) s' (WithLp.toLp 2 fun i => z i + B.shift x i) hG
  rw [inv] at this
  have l (u) : soft F B x u z = ∫⁻ y, .ofReal (∏ i, dens ((B.t • B.cov) i - (B.t • B.part F) i) (z i + B.shift x i - y i))
      ∂N (app (B.lift F x) u) (diagonal (B.t • B.part F) - B.lift F x * (B.e • times x.c)ᵀ) := by
    rw [soft, centre, lintegral_shift _ _ (measurable_wt _ z), lintegral_shift _ _ (measurable_weight _ fun i => z i + B.shift x i)]
    refine lintegral_congr fun y => ?_
    rw [wt]
    refine congrArg ENNReal.ofReal (prod_congr rfl fun i _ => congrArg₂ dens ?_ ?_)
    · simp only [Block.fine, smul_sub, Pi.sub_apply]
    · simp only [onto, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]; ring
  have r : wt (B.t • B.cov) (B.e • scale x.c s - B.shift x) z = .ofReal (∏ i, dens ((B.t • B.cov) i) (z i + B.shift x i - app (B.e • times x.c) s' i)) := by
    rw [wt]
    refine congrArg ENNReal.ofReal (prod_congr rfl fun i _ => congrArg (dens _) ?_)
    simp only [s', smul_mulVec, times_mulVec, Pi.sub_apply]; ring
  simp only [l, r, ← lintegral_mul_const _ (measurable_weight _ fun i => z i + B.shift x i)]
  exact this
end SetCounts
