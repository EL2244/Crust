import Moulin.Proof.Lines.Chain.DitherTry
import Block.Signer.Proof.Chain.Spec
/-! # The dither on a coset, for any row that fits -/
open Common Shared.Gauss Shared.Gauss.Numbers Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain.Dither
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace BlockSigner.Chain
open Classical Function Shared.Games
open scoped ENNReal
open MeasureTheory ProbabilityTheory
open Shared.Gauss.Numbers (RealPair gaussAt onCoset dens)
open Moulin.Proof.Renyi (γ γ1)
open Moulin (Fp)

abbrev Smooth (A : Mat) : Prop := Smoothing.Good ((floors .c32).1 ^ 2) ((floors .c32).2 ^ 2) A
variable {r : Row} {A : Mat} {μ : RealPair} {w : Vec 6 Fq} {y : Pair} (hF : Fitted r)
include hF
theorem fits : Fit r.d1 r.lift1 (floors .c32).1 ∧ Fit r.d2 r.lift2 (floors .c32).2 := by
  obtain ⟨⟨l1, l2⟩, ⟨a1, b1, c1, d1⟩, a2, b2, c2, d2⟩ := hF
  have pos {l s : ℕ} (h : q * l * (2 * s) + 1 = Moulin.P) : 0 < l := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero, zero_mul] at h; exact absurd h (by decide)
  exact ⟨⟨a1, gain_pos (pos l1), b1, ⟨c1, d1.1⟩, d1.2⟩, ⟨a2, gain_pos (pos l2), b2, ⟨c2, d2.1⟩, d2.2⟩⟩
theorem blur_apply : blur r A μ w y = ∫⁻ z, onCoset A
    (gaussAt (rest r.d1 r.lift1) (rest r.d2 r.lift2) (noisy r μ z)) w y ∂γ (Fin 2816) := by
  have : IsProbabilityMeasure (γ (Fin 2816)) := by unfold γ; infer_instance
  refine mix_apply _ (K := fun z => onCoset A (gaussAt _ _ (noisy r μ z)) w) (fun b => ?_) y
  simp only [onCoset_apply (fits hF).1.rest_pos (fits hF).2.rest_pos]
  exact (@measurable_if _ _ (_) _ _ _ _ _).mul (measurable_total _ _ _ _ _ _).inv
theorem normal_mix : ∫⁻ z, Dither.normal (rest r.d1 r.lift1) (rest r.d2 r.lift2) (noisy r μ z) y
    ∂γ (Fin 2816) = Dither.normal (width r.d1) (width r.d2) μ y := by
  obtain ⟨a, b⟩ := fits hF
  let f : Fin (5 * 256) ⊕ Fin (6 * 256) → ℝ → ℝ≥0∞ := Sum.elim
    (fun k t => .ofReal (dens (rest r.d1 r.lift1) (y.1 k - μ.1 k - gain r.lift1 * t)))
    fun k t => .ofReal (dens (rest r.d2 r.lift2) (y.2 k - μ.2 k - gain r.lift2 * t))
  have hf : ∀ k, Measurable (f k) := by
    rintro (k | k) <;>
      exact ((measurable_dens _).comp (measurable_const.sub (measurable_const_mul _))).ennreal_ofReal
  refine (lintegral_congr fun z => ?_).trans ((lintegral_pick spot_injective hf).trans ?_)
  · rw [Fintype.prod_sum_type, Dither.normal]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => congrArg (fun t => ENNReal.ofReal (dens _ t)) (sub_add_eq_sub_sub ..))
      (Finset.prod_congr rfl fun k _ => congrArg (fun t => ENNReal.ofReal (dens _ t)) (sub_add_eq_sub_sub ..))
  · rw [Fintype.prod_sum_type, Dither.normal]
    exact congrArg₂ _ (Finset.prod_congr rfl fun k _ => dens_conv a.gain_pos a.rest_pos a.width_pos a.split _)
      (Finset.prod_congr rfl fun k _ => dens_conv b.gain_pos b.rest_pos b.width_pos b.split _)
theorem blur_off (h : image A y ≠ w) : blur r A μ w y = 0 := by
  simp only [blur_apply hF, onCoset_apply (fits hF).1.rest_pos (fits hF).2.rest_pos, if_neg h, zero_mul, lintegral_zero]
theorem blur_shift (v : Pair) : blur r A (μ + ((fun k => (v.1 k : ℤ), fun k => (v.2 k : ℤ)) : RealPair)) (w + image A v) =
    (blur r A μ w).map (· + v) := by
  ext y
  obtain ⟨y, rfl⟩ := (Equiv.addRight v).surjective y
  refine Eq.trans ?_ (map_inj_apply (Equiv.addRight v).injective _ y).symm
  rw [blur_apply hF, blur_apply hF]
  refine lintegral_congr fun z => ?_
  rw [noisy, add_right_comm]
  exact onCoset_shift (fits hF).1.rest_pos.ne' (fits hF).2.rest_pos.ne' A (noisy r μ z) w v y
section
variable (G : Smooth A)
include G
theorem total_rest (μ w) : let S := total (rest r.d1 r.lift1) (rest r.d2 r.lift2) A μ w
    .ofReal (1 - 1 / 2 ^ 240) ≤ count * S ∧ count * S ≤ .ofReal (1 + 1 / 2 ^ 240) ∧ ∀ n, count * S * (n * S⁻¹) = count * n := by
  intro S
  obtain ⟨a, b⟩ := fits hF
  obtain ⟨l, u⟩ := total_near G a.floor_pos b.floor_pos a.le_rest b.le_rest μ w
  have h0 : S ≠ 0 := fun e => by
    rw [show total .. = 0 from e, mul_zero] at l
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 small.2)).not_ge l
  have h1 : S ≠ ⊤ := fun e => by
    rw [show total .. = ⊤ from e, ENNReal.mul_top count_ne_zero] at u
    exact ENNReal.ofReal_ne_top (top_le_iff.1 u)
  exact ⟨l, u, fun n => by rw [mul_comm n, mul_assoc, ← mul_assoc S, ENNReal.mul_inv_cancel h0 h1, one_mul]⟩
theorem le_blur : count * Dither.normal (width r.d1) (width r.d2) μ y ≤
    .ofReal (1 + 1 / 2 ^ 240) * blur r A μ (image A y) y := by
  rw [← normal_mix hF, blur_apply hF, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨-, u, e⟩ := total_rest hF G (noisy r μ z) (image A y)
  rw [onCoset_apply (fits hF).1.rest_pos (fits hF).2.rest_pos, if_pos rfl, ← e]
  exact mul_le_mul_left u _
theorem blur_le : .ofReal (1 - 1 / 2 ^ 240) * blur r A μ w y ≤
    count * Dither.normal (width r.d1) (width r.d2) μ y := by
  rw [← normal_mix hF, blur_apply hF, ← lintegral_const_mul' _ _ count_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  obtain ⟨l, -, e⟩ := total_rest hF G (noisy r μ z) w
  rw [onCoset_apply (fits hF).1.rest_pos (fits hF).2.rest_pos, ← e]
  refine mul_le_mul' l (mul_le_mul_left ?_ _)
  split_ifs
  exacts [le_rfl, zero_le]
theorem blur_le_gaussAt : count⁻¹ * blur r A μ w y ≤
    .ofReal swapped * gaussAt (width r.d1) (width r.d2) μ y := by
  obtain ⟨a, b⟩ := fits hF
  have p := sub_pos.2 small.2
  have h := (blur_le hF (μ := μ) (w := w) (y := y) G).trans
    (mul_le_mul_right (normal_le_gaussAt G a.floor_pos b.floor_pos a.le_width b.le_width μ y) _)
  rw [swapped, ENNReal.ofReal_div_of_pos p, ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.inv_mul_le_iff count_ne_zero count_ne_top, mul_left_comm,
    ← ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top]
  exact h
theorem swap_le (b : Vec 6 Fq) (F : Vec 6 Fq → Pair → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => mean (blur r A μ (w + b)) (F w)) ≤
    .ofReal swapped * mean (gaussAt (width r.d1) (width r.d2) μ) fun Z => F (image A Z - b) Z := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun Z => ?_
  rw [tsum_eq_single (image A Z - b) fun w hw => by rw [blur_off hF fun e => hw (eq_sub_of_add_eq e.symm), zero_mul, mul_zero],
    unif_w, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left (blur_le_gaussAt hF G) _
end
variable (x : Pair) (a : Both Fp) (d : Pair)
theorem dither_le : dither r d ≤ .ofReal (chain ^ 2816) * (unif (Both Fp) (residues r x a d) *
    Dither.normal (width r.d1) (width r.d2) (centre r (blank x a (residues r x a d))) (rounded r x a d)) := by
  rw [dither, Shared.Gauss.Numbers.pair_apply, each_apply, each_apply, unif_pair, Dither.normal, ENNReal.ofReal_pow chain_pos.le,
    show 2816 = 5 * 256 + 6 * 256 from rfl, ← regroup]
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
    (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
  exact mul_le_mul' (one fun k => (ga_le (fits hF).1 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
    (one fun k => (ga_le (fits hF).2 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
theorem try_le (G : Smooth A) (F : Pair → Pair → ℝ≥0∞) :
    mean (dither r) (fun d => F (residue r (modP x - a) d) (d + residue r (modP x - a) d)) ≤
    .ofReal dithered * mean (unif (Both Fp)) fun e => mean (unif (Vec 6 Fq)) fun w =>
      mean (blur r A (centre r (blank x a e)) w) fun y => F (blank x a e).e (back r (blank x a e) y) := by
  let H (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 * (unif (Vec 6 Fq) (image A p.2) *
    (blur r A (centre r (blank x a p.1)) (image A p.2) p.2 * F (blank x a p.1).e (back r (blank x a p.1) p.2)))
  calc _ ≤ ∑' d, .ofReal dithered * H (residues r x a d, rounded r x a d) := ENNReal.tsum_le_tsum fun d => by
        simp only [H, back_rounded, blank_e, ← mul_assoc]
        refine mul_le_mul_left ((dither_le hF x a d).trans ?_) _
        rw [show dithered = chain ^ 2816 * (1 + 1 / 2 ^ 240) from rfl, ENNReal.ofReal_mul (pow_pos chain_pos _).le, mul_assoc,
          mul_assoc, mul_assoc, unif_w]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm, ← ENNReal.mul_le_iff_le_inv count_ne_zero count_ne_top]
        exact le_blur hF G
    _ ≤ .ofReal dithered * ∑' p, H p := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (pair_injective _ x a) H) _
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun e => ?_
        simp only [H]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        unfold mean
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact ENNReal.tsum_le_tsum fun y => ENNReal.le_tsum (f := fun w => unif (Vec 6 Fq) w *
          (blur r A (centre r (blank x a e)) w y * F (blank x a e).e (back r (blank x a e) y))) (image A y)
end BlockSigner.Chain
