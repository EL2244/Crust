import Rime.Proof.Figures.Bridge
import Rime.Proof.Figures.Normal
import Rime.Proof.Figures.Plan
import Rime.Proof.Lemmas.Gaussian.HintSplitCos
import Rime.Proof.Lemmas.Gaussian.HintSplitMaj2
import Rime.Proof.Lemmas.Gaussian.HintTheta
open Common Rime.Lemmas Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games Real MeasureTheory
open Rime.Lemmas.Hybrids (nsq Nd NdV)
open Rime.Lemmas.GaussianHints.SplitMaj (SigV)
open scoped ENNReal

section
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
omit [DecidableEq ι] in
theorem narrowed {σ v : ι → ℝ} {T B : ℝ} (hσ : ∀ i, 0 < σ i) (hb : 0 < nsq σ v) (hT : 0 < T) (hB : 0 < B)
    (e : B ^ 2 = nsq σ v + T ^ 2) (z : ι → ℝ) (y : ℝ) :
    Nd σ z * dens T (y - ∑ i, z i * v i / σ i ^ 2) = dens B y * NdV σ (T / B) v fun i => z i - v i * (y / B ^ 2) := by
  set l := ∑ i, z i * v i / σ i ^ 2 with hl
  have a : nsq σ (fun i => z i - v i * (y / B ^ 2)) = nsq σ z - 2 * (y / B ^ 2) * l + (y / B ^ 2) ^ 2 * nsq σ v := by
    simp only [nsq, hl, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by have := (hσ i).ne'; field_simp; ring
  have b : ∑ i, (z i - v i * (y / B ^ 2)) * v i / σ i ^ 2 = l - y / B ^ 2 * nsq σ v := by
    simp only [nsq, hl, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by have := (hσ i).ne'; field_simp
  have x : -nsq σ z / 2 + -(y - l) ^ 2 / (2 * T ^ 2) = -y ^ 2 / (2 * B ^ 2) +
      -(nsq σ z - 2 * (y / B ^ 2) * l + (y / B ^ 2) ^ 2 * nsq σ v +
        (1 / (T / B) ^ 2 - 1) * (l - y / B ^ 2 * nsq σ v) ^ 2 / nsq σ v) / 2 := by
    rw [div_pow T B, e]; field_simp; ring
  have x' := congrArg exp x
  rw [exp_add, exp_add] at x'
  simp only [Nd, NdV, dens, Gauss.rho, Hybrids.rho, a, b]
  generalize (∏ i, (σ i * √(2 * π))⁻¹) = P
  rw [mul_div_assoc', mul_assoc, x']; field_simp
attribute [local instance 2000] Classical.propDecidable in
theorem coset_mass (Ab : (ι → ℤ) →+ G) {σ : ι → ℝ} {ω ε : ℝ} (hA : Function.Surjective Ab) (hσ : ∀ i, 0 < σ i)
    (h0 : 0 < ω) (h1 : ω ^ 2 ≤ 1) (hε : 0 ≤ ε) (hg : GaussianHints.Good Ab (fun i => ω * σ i) ε) (w : G) :
    ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (Nd σ fun i => z i) else 0) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G)) (ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  have := (smoothA_holds ι G Ab (fun i => ω * σ i) ε (Matrix.diagonal fun i => σ i ^ 2) 0 hA
    (fun i => mul_pos h0 (hσ i)) hε hg ?_).1 w
  · simpa only [SplitCos.pdfM_diag hσ, Pi.zero_apply, sub_zero] using this
  · rw [Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => by simp only [Pi.zero_apply, mul_pow]; nlinarith [sq_nonneg (σ i)]
attribute [local instance 2000] Classical.propDecidable in
theorem coset_joined (Ab : (ι → ℤ) →+ G) {σ v : ι → ℝ} {ω ε T B : ℝ} (hA : Function.Surjective Ab) (hσ : ∀ i, 0 < σ i)
    (h0 : 0 < ω) (hε : 0 ≤ ε) (hg : GaussianHints.Good Ab (fun i => ω * σ i) ε) (hT : 0 < T) (hB : 0 < B)
    (e : B ^ 2 = nsq σ v + T ^ 2) (h : ω ^ 2 * B ^ 2 ≤ T ^ 2) (w : G) (y : ℝ) :
    ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (Nd σ (fun i => z i) * dens T (y - ∑ i, z i * v i / σ i ^ 2)) else 0) ∈
      Set.Icc (.ofReal (dens B y) * ENNReal.ofReal ((1 - ε) / Fintype.card G))
        (.ofReal (dens B y) * ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  have n : 0 ≤ nsq σ v := sum_nonneg fun i _ => sq_nonneg _
  have r1 : (T / B) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; linarith
  have r2 : ω ^ 2 ≤ (T / B) ^ 2 := by rw [div_pow, le_div_iff₀ (by positivity)]; exact h
  rcases n.eq_or_lt with z0 | p
  · have v0 : ∀ i, v i = 0 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i / σ i)).1 z0.symm i (mem_univ i)
      simpa [(hσ i).ne'] using this
    obtain rfl : B = T := (pow_left_inj₀ hB.le hT.le two_ne_zero).1 (by rw [e, ← z0, zero_add])
    have m := coset_mass Ab hA hσ h0 (r2.trans r1) hε hg w
    simp only [v0, mul_zero, zero_div, sum_const_zero, sub_zero, mul_comm (Nd σ _), ENNReal.ofReal_mul (dens_pos hB y).le,
      SplitCos.tsum_ite_mul]
    exact ⟨mul_le_mul_right m.1 _, mul_le_mul_right m.2 _⟩
  · have m := (smoothA_holds ι G Ab (fun i => ω * σ i) ε (SigV σ v (T / B)) (fun i => v i * (y / B ^ 2)) hA
      (fun i => mul_pos h0 (hσ i)) hε hg ?_).1 w
    · simp only [SplitMaj.pdfM_SigV hσ p.ne' (div_pos hT hB)] at m
      simp only [narrowed hσ p hT hB e, ENNReal.ofReal_mul (dens_pos hB y).le, SplitCos.tsum_ite_mul]
      exact ⟨mul_le_mul_right m.1 _, mul_le_mul_right m.2 _⟩
    · rw [← sub_add_sub_cancel _ (Matrix.diagonal fun i => (T / B * σ i) ^ 2), Matrix.diagonal_sub]
      exact (SplitMaj.SigV_psd (fun i => (hσ i).ne') p r1).add
        (Matrix.PosSemidef.diagonal fun i => by simp only [Pi.zero_apply, mul_pow]; nlinarith [sq_nonneg (σ i)])
end

theorem eps_le_half : 0 ≤ eps ∧ eps ≤ 1 / 2 := by unfold eps; norm_num
attribute [local instance 2000] Classical.propDecidable in
theorem joins : Joins := fun A s c N w φ μ T hA hZ hV hφ hT h => by
  have V0 : 0 < s.V := lt_trans (by norm_num) hV
  obtain ⟨w1, w2⟩ := width_pos (h := 1) one_pos V0
  have hσ : ∀ i, 0 < sig s.V i := Ring.blk_pos w1 w2
  have Z1 : ((64 * 1 ^ 2 * s.V : ℕ) : ℝ) = s.Z := by rw [hZ]; norm_num
  have n := nsq_shift (D := 1) one_pos V0 c N
  have n0 : 0 ≤ nsq (sig s.V) (shiftOf 1 c N) := sum_nonneg fun i _ => sq_nonneg _
  have b2 : s.b (energy c N) ^ 2 = nsq (sig s.V) (shiftOf 1 c N) := by rw [Shape.b, ← Z1, ← n, sq_sqrt n0]
  have ω0 : 0 < s.ω := div_pos (by norm_num) (sqrt_pos.2 (by exact_mod_cast V0))
  rw [b2] at h ⊢
  set B := √(nsq (sig s.V) (shiftOf 1 c N) + T ^ 2)
  have e : B ^ 2 = _ := sq_sqrt (by positivity)
  have hB : 0 < B := sqrt_pos.2 (by positivity)
  have ω1 : s.ω ^ 2 ≤ 1 := by nlinarith [pow_pos hT 2, pow_pos ω0 2]
  have su : Function.Surjective (abar A) := fun u => by
    obtain ⟨x, hx⟩ := image_surjective A (vq.symm u)
    exact ⟨ix x, by rw [← vq_image, hx, AddEquiv.apply_symm_apply]⟩
  obtain ⟨e0, e1⟩ := eps_le_half
  have g := good_omega hA s V0
  have m := coset_mass (abar A) su hσ ω0 ω1 e0 g (vq w)
  have j := coset_joined (abar A) su hσ ω0 e0 g hT hB e (e ▸ h) (vq w)
  obtain ⟨law, z0, z1⟩ := onCoset_eq w1 w2 A 0 w
  set P := ∏ i, (sig s.V i * √(2 * π))⁻¹ with hP
  have P0 : 0 < P := prod_pos fun i _ => by have := hσ i; positivity
  set f := fun x : Pair => if Common.image A x = w then ENNReal.ofReal (weight √((1 : ℕ) * (32 * s.V) : ℝ) √((1 : ℕ) * s.V : ℝ) 0 x) else 0
  have wt : ∀ x : Pair, P * weight √((1 : ℕ) * (32 * s.V) : ℝ) √((1 : ℕ) * s.V : ℝ) 0 x = Nd (sig s.V) fun i => ((ix x i : ℤ) : ℝ) := fun x => by
    simp only [weight, ix_zero, Pi.zero_apply, sub_zero]; rfl
  rw [← tsum_coset] at m
  have mz : .ofReal P * ∑' x, f x = ∑' x : Pair, if Common.image A x = w then ENNReal.ofReal (Nd (sig s.V) fun i => ((ix x i : ℤ) : ℝ)) else 0 := by
    simp only [f, ← SplitCos.tsum_ite_mul, ← ENNReal.ofReal_mul P0.le, wt]
  let l : Pair → ℝ := fun x => 2 * cross c N x / s.Z
  have jz : ∀ y, .ofReal P * ∑' x, f x * .ofReal (dens T (y - l x)) ∈ Set.Icc _ _ := fun y => by
    have := j y
    rw [← tsum_coset] at this
    convert this using 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [f, l, inner_shift (D := 1) one_pos V0, Z1, Nat.cast_one, mul_one]
    split_ifs
    · rw [← mul_assoc, ← ENNReal.ofReal_mul P0.le, ← ENNReal.ofReal_mul (mul_pos P0 (weight_pos ..)).le]
      have := wt x
      simp only [Nat.cast_one] at this
      rw [this]
    · simp
  rw [← mz] at m
  have c0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.2 P0).ne'
  have ec0 : 0 < ec := div_pos (by linarith) (by linarith)
  have he : ENNReal.ofReal ((1 + eps) / Fintype.card (Ring.Vq 6)) ≤
      .ofReal ec * .ofReal ((1 - eps) / Fintype.card (Ring.Vq 6)) := by
    rw [← ENNReal.ofReal_mul ec0.le, ec, ← mul_div_assoc, div_mul_cancel₀ _ (by linarith)]
  have sum : ∀ y, ∑' x, onCoset A (wide 1 s.V 0) w x * .ofReal (dens T (y - l x)) =
      (∑' x, f x * .ofReal (dens T (y - l x))) / ∑' x, f x := fun y => by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => by rw [wide, law, wP_apply z0 z1, mul_right_comm]
  have hf : Measurable fun y => ENNReal.ofReal (φ - exp (μ - y)) := by fun_prop
  simp only [avg, ofReal_put hφ, sub_sub μ]
  refine ⟨mix_le _ l hT hB hf fun y => ?_, ?_⟩
  · rw [sum, ENNReal.div_le_iff z0 z1]
    exact SplitCos.ratio_le c0 ENNReal.ofReal_ne_top (jz y).2 m.1
      (by rw [mul_comm (ENNReal.ofReal ec), mul_assoc]; gcongr)
  · have e0' : ENNReal.ofReal ec ≠ 0 := (ENNReal.ofReal_pos.2 ec0).ne'
    rw [← ENNReal.inv_mul_le_iff e0' ENNReal.ofReal_ne_top]
    refine le_mix _ l hT hB hf fun y => ?_
    rw [sum, ENNReal.le_div_iff_mul_le (.inl z0) (.inl z1), mul_assoc, ENNReal.inv_mul_le_iff e0' ENNReal.ofReal_ne_top]
    exact SplitCos.ratio_le c0 ENNReal.ofReal_ne_top ((mul_left_comm ..).trans_le (mul_le_mul_right m.2 _))
      (jz y).1 (by rw [mul_left_comm]; gcongr)
end Rime.Constants
