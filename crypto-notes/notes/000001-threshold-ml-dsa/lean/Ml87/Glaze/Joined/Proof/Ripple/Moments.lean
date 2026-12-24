import Ml87.Glaze.Joined.Proof.Ripple.Wave
import Ml87.Glaze.Joined.Proof.Ripple.Bound
import Ml87.Glaze.Joined.Proof.Ripple.Numbers
import Ml87.Glaze.Joined.Proof.Ripple.Masses
-- A copy of `Glaze.Joined.Proof.Ripple.Moments` at the constants of ML-DSA-87.
/-! # The hidden part of a score, given the nonce -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Matrix
open Common.Lattice (form)
attribute [local irreducible] images
variable {L : Line} {A : Mat} {P : Signs}

/-- A normal weight on the coordinates, summed over a coset. -/
theorem coset_weight {S : Matrix (Fin (15 * 256)) (Fin (15 * 256)) ℝ} {M : Matrix (Fin (15 * 256)) (Fin 257) ℝ} {g D : Fin 257 → ℝ} {w : ℝ} (f : Frame S M g)
    (sm : ∀ S', (S' - w • S).PosSemidef → (images A).Smooth S' (2⁻¹ ^ 110)) (w1 : w < 1) (hD : ∀ j, 0 ≤ D j) (hw : ∀ j, (1 + D j * g j) * w ≤ 1)
    (a : Fin 257 → ℝ) (c : Fin (15 * 256) → ℝ) (t : Common.Vec 8 Fq) :
    (∑' y : Coef, if image A (parts y) = t then ENNReal.ofReal (JointTest.normal S (fun i => y i - c i) * ∏ j, exp (-(D j * (a j + coords S M (fun i => y i - c i) j) ^ 2) / 2)) else 0) ≤
      .ofReal ((∏ j, (√(1 + D j * g j))⁻¹ * exp (-(D j * a j ^ 2) / (2 * (1 + D j * g j)))) * ((1 + 2⁻¹ ^ 110) * (images A).share)) := by
  have p (j) : 0 < 1 + D j * g j := by have := hD j; have := f.nonneg j; positivity
  have := f.above (e := fun j => D j / (1 + D j * g j)) (sub_pos.2 w1) fun j => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (p j)]; linarith [hw j]
  rw [sub_sub_cancel] at this
  have b := ((sm _ this).2.2 (c + M *ᵥ fun j => -(D j * a j) / (1 + D j * g j)) t).2
  have C0 : 0 ≤ ∏ j, (√(1 + D j * g j))⁻¹ * exp (-(D j * a j ^ 2) / (2 * (1 + D j * g j))) := prod_nonneg fun j _ => by positivity
  rw [ENNReal.ofReal_mul C0]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right b _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [images_image, f.tilted hD, ENNReal.ofReal_mul C0, mul_ite, mul_zero]
  congr 4; funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
/-- The mass of a nonce, with its normaliser at the two ends. -/
theorem nonceLaw_within (s : Signer L A P) (g : Vec 257) {y : Coef} (hy : Inside (image A (parts y))) : Within (.ofReal (1 + 2⁻¹ ^ 108)) (nonceLaw (images A) P g y)
    (.ofReal ((images A).share * Prem.kept A)⁻¹ * .ofReal (JointTest.normal (noise P) ((fun i => (y i : ℝ)) - Proof.wide P *ᵥ g.ofLp))) := by
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  obtain ⟨l, u⟩ := inv_over_mem s.honest.2.2 η1 s.honest.2.2.2.1 (Proof.wide P *ᵥ g.ofLp)
  have z : 0 < (images A).share * Prem.kept A := mul_pos s.honest.2.2.1 (size_pos' A)
  rw [nonceLaw_apply s.honest.2.1 s.honest.2.2 η1, if_pos ((mem_good A _).2 (by rw [images_image]; exact hy)), mul_comm, Within, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ⟨mul_le_mul_left (u.trans (ENNReal.ofReal_le_ofReal ?_)) _, mul_le_mul_left (le_trans ?_ (mul_le_mul_right l _)) _⟩
  · rw [mul_inv]
    exact mul_le_mul_of_nonneg_right (by rw [inv_le_comm₀ (by norm_num) (by norm_num)]; norm_num) (inv_pos.2 z).le
  · rw [← ENNReal.ofReal_mul (by norm_num), mul_inv (1 + 2⁻¹ ^ 110 : ℝ), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (inv_pos.2 z).le (by norm_num))

/-- A frame for a signer: a rotation `U` of the latent, and the squared lengths `g`. -/
structure Framed (P : Signs) (U : Matrix (Fin 257) (Fin 257) ℝ) (g : Fin 257 → ℝ) : Prop where
  (u1 : U * Uᵀ = 1) (u2 : Uᵀ * U = 1) (frame : Frame P.cov (Proof.wide P * U) g)
namespace Framed
variable {U : Matrix (Fin 257) (Fin 257) ℝ} {g : Fin 257 → ℝ} (f : Framed P U g)
include f
theorem less_const (e : ℝ) : less P.cov (Proof.wide P * U) (fun _ => e) = P.cov - e • (Proof.wide P * (Proof.wide P)ᵀ) := by
  rw [less, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, f.u1, Matrix.one_mul]
theorem noise_eq : less P.cov (Proof.wide P * U) 1 = noise P := (f.less_const 1).trans (by rw [one_smul, wide_mul, noise])
theorem dot (x y : Fin 257 → ℝ) : Uᵀ *ᵥ x ⬝ᵥ Uᵀ *ᵥ y = x ⬝ᵥ y := by rw [← dot_wide, mulVec_mulVec, f.u1, one_mulVec]
theorem le (h : L ∈ lines) (s : Signer L A P) (j : Fin 257) : g j ≤ 1 - omega L := by
  have o := (lineFacts h).omega
  have a := s.room.dotProduct_mulVec_nonneg (P.cov⁻¹ *ᵥ (Proof.wide P * U) *ᵥ Pi.single j 1)
  have c (i) : ((Proof.wide P * U)ᵀ *ᵥ P.cov⁻¹ *ᵥ (Proof.wide P * U) *ᵥ Pi.single j 1) i = g i * (Pi.single j 1 : Fin 257 → ℝ) i := f.frame.coords_wide _ i
  have e : P.lift * P.liftᵀ = (Proof.wide P * U) * (Proof.wide P * U)ᵀ := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, f.u1, Matrix.one_mul, wide_mul]
  rw [e] at a
  have un := f.frame.unit
  generalize Proof.wide P * U = M at a c
  rw [star_trivial, sub_mulVec, smul_mulVec, mulVec_mulVec _ P.cov, mul_nonsing_inv _ un, one_mulVec, ← mulVec_mulVec _ M, dotProduct_sub, dotProduct_smul,
    dot_wide M, dot_wide M, funext c] at a
  simp only [dotProduct, smul_eq_mul] at a
  rw [Fintype.sum_eq_single j fun i hi => by simp [hi], Fintype.sum_eq_single j fun i hi => by simp [hi]] at a
  simp only [Pi.single_eq_same, mul_one] at a
  nlinarith [f.frame.nonneg j, o.2]
theorem wide_key (s : Signer L A P) : (Proof.wide P * U) *ᵥ Uᵀ *ᵥ P.key.ofLp = P.shift.ofLp := by
  rw [mulVec_mulVec, Matrix.mul_assoc, f.u1, Matrix.mul_one, Proof.wide_key P s.honest.1]
theorem key_sq (s : Signer L A P) : ∑ j, (Uᵀ *ᵥ P.key.ofLp) j ^ 2 = P.len ^ 2 := by
  rw [← P.norm_key_sq s.honest.1, ← real_inner_self_eq_norm_sq, inner_vec, ← f.dot]; simp only [dotProduct, sq]
theorem gap_eq (s : Signer L A P) : ∑ j, (1 - g j) * (Uᵀ *ᵥ P.key.ofLp) j ^ 2 = P.gap := by
  have a := f.frame.form_sub 0 (-(Uᵀ *ᵥ P.key.ofLp))
  rw [mulVec_neg, f.wide_key s, zero_sub, neg_neg] at a
  have b : P.shiftSq = form P.cov⁻¹ P.shift.ofLp := by rw [Party.shiftSq, inner_vec, toEuclideanLin_vec]; rfl
  rw [Party.gap, b, a, ← f.key_sq s]
  simp [form, coords, sub_mul, sum_sub_distrib]
end Framed

/-- The constant, the curvature and the slopes of the score as a function of the standard normal vector. -/
def base (L : Line) (P : Signs) : ℝ := P.len ^ 2 / 2 - L.t / (1 + L.t) * P.len ^ 2 / 2 + 257 / 2 * log (1 + L.t)
def slope (L : Line) (P : Signs) (U : Matrix (Fin 257) (Fin 257) ℝ) (j : Fin 257) : ℝ := (Uᵀ *ᵥ P.key.ofLp) j / (1 + L.t)
def centre (P : Signs) (U : Matrix (Fin 257) (Fin 257) ℝ) (y : Coef) : Fin 257 → ℝ := coords P.cov (Proof.wide P * U) fun i => y i + P.shift i
variable {U : Matrix (Fin 257) (Fin 257) ℝ} {g : Fin 257 → ℝ}
theorem wscore_eq (t0 : 0 ≤ L.t) (s : Signer L A P) (f : Framed P U g) (x : Vec 257) :
    quad (base L P) (L.t / (1 + L.t)) (slope L P U) (Uᵀ *ᵥ (√(1 + L.t) • x + P.key).ofLp) = wscore L.t P x := by
  have p : 0 < 1 + L.t := by linarith
  have a (n : Vec 257) : ∑ j, slope L P U j * (Uᵀ *ᵥ n.ofLp) j = Inner.inner ℝ P.key n / (1 + L.t) := by
    rw [inner_vec, ← f.dot, dotProduct, sum_div]; exact sum_congr rfl fun j _ => by rw [slope]; ring
  have b (n : Vec 257) : ∑ j, (Uᵀ *ᵥ n.ofLp) j ^ 2 = ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec, ← f.dot]; simp only [dotProduct, sq]
  rw [quad, a, b, norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, P.norm_key_sq s.honest.1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt p.le,
    wscore, Party.padded, base, real_inner_comm P.key]
  field_simp; ring
/-- The hidden part of the score, given the nonce. -/
def hidden (L : Line) (P : Signs) (U : Matrix (Fin 257) (Fin 257) ℝ) (g : Fin 257 → ℝ) (y : Coef) : Measure ℝ :=
  (Measure.pi fun j => gaussianReal (centre P U y j) (1 - g j).toNNReal).map (quad (base L P) (L.t / (1 + L.t)) (slope L P U))
theorem lintegral_hidden (t0 : 0 ≤ L.t) (s : Signer L A P) (f : Framed P U g) (hg : ∀ j, g j < 1) (y : Coef) (n : ℤ) :
    ∫⁻ x, .ofReal (JointTest.normal (noise P) ((fun i => (y i : ℝ)) - Proof.wide P *ᵥ (√(1 + L.t) • x).ofLp)) * dithered (wscore L.t P x) n ∂stdGaussian (Vec 257) =
      .ofReal (JointTest.normal P.cov fun i => y i + P.shift i) * untilted (hidden L P U g y) n := by
  have mH : Measurable fun θ => ENNReal.ofReal (exp (-θ)) * dithered θ n := Measurable.mul (by fun_prop) (measurable_dithered n)
  set q := quad (base L P) (L.t / (1 + L.t)) (slope L P U) with hq
  have mq : Measurable q := measurable_quad ..
  have mU : Measurable fun x : Vec 257 => Uᵀ *ᵥ x.ofLp := by unfold mulVec dotProduct; fun_prop
  let G (x : Vec 257) : ℝ≥0∞ := .ofReal (JointTest.normal (noise P) ((fun i => y i + P.shift i) - Proof.wide P *ᵥ x.ofLp)) * (.ofReal (exp (-q (Uᵀ *ᵥ x.ofLp))) * dithered (q (Uᵀ *ᵥ x.ofLp)) n)
  have mG : Measurable G := (measurable_density P _).mul (mH.comp (mq.comp mU))
  rw [untilted, hidden, lintegral_map mH mq, centre, ← f.frame.conditional hg _ (F := fun x => .ofReal (exp (-q x)) * dithered (q x) n) (mH.comp mq), f.noise_eq]
  refine .trans ?_ ((lintegral_widened t0 P.key mG).trans ((lintegral_rotate f.u1 f.u2 mG).trans (lintegral_congr fun x => ?_)))
  · refine lintegral_congr fun x => ?_
    simp only [G, hq, wscore_eq t0 s f]
    rw [P.norm_key_sq s.honest.1, mul_left_comm, ← mul_assoc (ENNReal.ofReal (exp _)), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    have e : (fun i => (y i : ℝ) + P.shift i) - Proof.wide P *ᵥ (√(1 + L.t) • x + P.key).ofLp = (fun i => (y i : ℝ)) - Proof.wide P *ᵥ (√(1 + L.t) • x).ofLp := by
      rw [WithLp.ofLp_add, mulVec_add, Proof.wide_key P s.honest.1]; funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e, wscore, Party.padded, add_neg_cancel, exp_zero, ENNReal.ofReal_one, one_mul]
  · simp only [G, mulVec_mulVec, f.u2, one_mulVec, Function.comp]

theorem exists_wave (h : L ∈ lines) (s : Signer L A P) : ∃ ν F E, Wave L A P ν F E := by
  obtain ⟨U, g, u1, u2, fr⟩ := exists_frame s.honest.1.1 (Proof.wide P)
  have f : Framed P U g := ⟨u1, u2, fr⟩
  have o := (lineFacts h).omega; have tm := (lineFacts h).t
  have t0 : 0 < L.t := by linarith [tm.1]
  have p : 0 < 1 + L.t := by linarith
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  have hv (j) : omega L ≤ 1 - g j ∧ 1 - g j ≤ 1 := ⟨by linarith [f.le h s j], by linarith [fr.nonneg j]⟩
  have v0 (j) : 0 < 1 - g j := by linarith [(hv j).1, o.1]
  set τ := L.t / (1 + L.t) with hτ
  have τ0 : 0 < τ := by positivity
  let E (φ : ℝ) (y : Coef) : ℝ := ∏ j, fall φ (bee L φ) (1 - g j) (slope L P U j + τ * centre P U y j)
  let F (φ : ℝ) (y : Coef) : ℝ := (∏ j, pre (bee L φ) (1 - g j)) * E φ y
  have b0 (φ) : 0 ≤ bee L φ := sq_nonneg _
  have pw (φ y) (m : ℕ) : E φ y ^ m = ∏ j, exp (-(prec L m φ (1 - g j) * (slope L P U j / τ + centre P U y j) ^ 2) / 2) := by
    rw [← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    have := b0 φ
    rw [fall, ← exp_nat_mul, prec]
    congr 1
    rw [show slope L P U j + τ * centre P U y j = τ * (slope L P U j / τ + centre P U y j) by field_simp]
    generalize slope L P U j / τ + centre P U y j = Z
    rw [show φ ^ 2 * (1 - g j) * (τ * Z) ^ 2 = bee L φ * (1 - g j) * Z ^ 2 by rw [bee, ← hτ]; ring]
    field_simp
  have hk : ∑ j, slope L P U j ^ 2 = L.B ^ 2 / (1 + L.t) ^ 3 := by
    simp only [slope, div_pow, ← sum_div, f.key_sq s, s.len, sq_sqrt p.le]; field_simp
  have hD : (L.reserve / 10 ^ 4 : ℝ) ^ 2 / (1 + L.t) ^ 3 ≤ ∑ j, (1 - g j) * slope L P U j ^ 2 := by
    simp only [slope, div_pow _ (1 + L.t), ← mul_div_assoc, ← sum_div, f.gap_eq s]
    rw [pow_succ' (1 + L.t) 2, ← div_div]; gcongr; exact s.gap
  have room {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) {m x : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 16) (x0 : 0 ≤ x) (x1 : x ≤ 1 + L.t) (j) : (1 + prec L m φ (1 - g j) * x) * omega L ≤ 1 := by
    obtain ⟨a, b⟩ := prec_mem (L := L) (φ := φ) m0 (v0 j).le
    have r := sqrt_nonneg (bee L φ)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith [o.1])) (narrow h h0 h1).le
    have := mul_le_mul (b.trans (show _ ≤ 8 * √(bee L φ) by nlinarith)) x1 x0 (by positivity)
    linarith
  have inv1 {x : ℝ} (x0 : 0 ≤ x) : (√(1 + x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith))
  have sh := s.honest.2.2.1
  -- The moments on a coset, under `𝒬`.
  have onQ {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) (w) (m : ℕ) (m1 : (m : ℝ) ≤ 16) {C : ℝ} (C0 : 0 ≤ C) : mean (onCoset (images A) P w) (fun y => .ofReal (C * E φ y ^ m)) ≤
      .ofReal (es * (C * ∏ j, (√(1 + prec L m φ (1 - g j) * g j))⁻¹ * exp (-(prec L m φ (1 - g j) * (slope L P U j / τ) ^ 2) / (2 * (1 + prec L m φ (1 - g j) * g j))))) := by
    obtain ⟨N, N1, -, N3⟩ := (Proof.cosetMass _ _ _ (images A) _ P η1 s.honest).2 w
    have N0 : 0 < N := lt_of_lt_of_le (by have := sub_pos.2 η1; positivity) N1
    have b := coset_weight fr s.smooth (by linarith [o.2]) (fun j => (prec_mem (L := L) (φ := φ) m.cast_nonneg (v0 j).le).1)
      (fun j => room h0 h1 m.cast_nonneg m1 (fr.nonneg j) (by linarith [v0 j]) j) (fun j => slope L P U j / τ) (-P.shift.ofLp) w
    refine le_trans (le_of_eq ?_) ((mul_le_mul_right b (.ofReal (C / N))).trans ?_)
    · rw [mean, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [N3, images_image, ite_mul, zero_mul, mul_ite, mul_zero, ← ENNReal.ofReal_mul (div_nonneg (normal_nonneg ..) N0.le), ← ENNReal.ofReal_mul (by positivity), pw]
      simp only [Pi.neg_apply, sub_neg_eq_add, centre]
      congr 2; ring
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have X0 : 0 ≤ ∏ j, (√(1 + prec L m φ (1 - g j) * g j))⁻¹ * exp (-(prec L m φ (1 - g j) * (slope L P U j / τ) ^ 2) / (2 * (1 + prec L m φ (1 - g j) * g j))) :=
        prod_nonneg fun j _ => by positivity
      generalize (∏ j : Fin (256 + 1), _ : ℝ) = X at X0 ⊢
      have : (1 + 2⁻¹ ^ 110) * (images A).share / N ≤ es := by
        rw [es, smoothFactor, div_le_div_iff₀ N0 (sub_pos.2 η1), mul_assoc]; gcongr; rwa [mul_comm]
      calc C / N * (X * ((1 + 2⁻¹ ^ 110) * (images A).share)) = (1 + 2⁻¹ ^ 110) * (images A).share / N * (C * X) := by ring
        _ ≤ _ := by gcongr
  have e0 : 0 ≤ es := by unfold es smoothFactor; have := sub_pos.2 η1; positivity
  have hz (j) : slope L P U j ^ 2 ≤ (L.t / (1 + L.t) * (slope L P U j / τ)) ^ 2 := le_of_eq (by rw [← hτ]; field_simp)
  have drop {D x z : Fin 257 → ℝ} (D0 : ∀ j, 0 ≤ D j * x j) : ∏ j, (√(1 + D j * x j))⁻¹ * exp (z j) ≤ ∏ j, exp (z j) :=
    prod_le_prod₀ (fun j _ => by positivity) fun j _ => mul_le_of_le_one_left (exp_pos _).le (inv1 (D0 j))
  have P0 (φ) (m : ℕ) (j) := (prec_mem (L := L) (φ := φ) m.cast_nonneg (v0 j).le).1
  refine ⟨hidden L P U g, F, E, fun y => (Measure.isProbabilityMeasure_map_iff (measurable_quad ..).aemeasurable).2 inferInstance, fun y n hy => ?_, fun φ y => ?_, fun φ φ' y h0 h1 => ?_,
    fun φ w h0 h1 => ⟨?_, ?_⟩, fun φ w h0 h1 => ⟨?_, ?_⟩⟩
  · rw [massOf, spherical_chi, div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 (mul_pos sh (size_pos' A))).le, mul_assoc,
      ← lintegral_hidden t0.le s f (fun j => sub_pos.1 (v0 j)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Within,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    constructor <;> refine lintegral_mono fun x => ?_
    · exact (mul_le_mul_left (nonceLaw_within s _ hy).1 _).trans_eq (by simp only [mul_assoc])
    · exact (mul_assoc ..).symm.trans_le ((mul_le_mul_left (nonceLaw_within s _ hy).2 _).trans_eq (mul_assoc ..))
  · exact (norm_charFun_quad _ _ _ _ _ _ v0).trans_eq prod_mul_distrib
  · have E0 (φ) : 0 ≤ E φ y := prod_nonneg fun j _ => (exp_pos _).le
    have a : 0 ≤ ∏ j, pre (bee L φ) (1 - g j) := prod_nonneg fun j _ => (pre_mem (b0 φ)).1
    exact ⟨mul_nonneg a (E0 φ), (mul_le_of_le_one_left (E0 φ) (prod_le_one₀ (fun j _ => (pre_mem (b0 φ)).1) fun j _ => (pre_mem (b0 φ)).2)).trans
      (prod_le_prod₀ (fun j _ => (exp_pos _).le) fun j _ => fall_anti h0 h1 (v0 j).le)⟩
  · simp only [F, mul_pow]
    refine (onQ h0 h1 w 2 (by norm_num) (sq_nonneg _)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ e0))
    have a := prod_pre (φ := φ) h hv
    have b := prod_fall (φ := φ) (s := 2) (σ := 1) (g := g) h hv hk hD le_rfl le_rfl (fun j => ⟨fr.nonneg j, by linarith⟩) hz
    simp only [sub_sub_cancel] at a
    rw [prod_mul_distrib, ← mul_assoc, ← prod_pow, ← prod_mul_distrib, ← exp_nat_mul, mul_neg]
    rw [mul_one] at b
    exact mul_le_mul a b (prod_nonneg fun j _ => (exp_pos _).le) (sq_nonneg _)
  · have := onQ h0 h1 w 2 (by norm_num) zero_le_one
    simp only [one_mul] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((drop fun j => mul_nonneg (P0 φ 2 j) (fr.nonneg j)).trans ?_) e0))
    have b := prod_fall (φ := φ) (s := 2) (σ := 1) (g := g) h hv hk hD le_rfl le_rfl (fun j => ⟨fr.nonneg j, by linarith⟩) hz
    rw [mul_one] at b; rw [← exp_nat_mul, mul_neg]; exact b
  · have := onQ h0 h1 w 16 (by norm_num) zero_le_one
    simp only [one_mul] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((drop fun j => mul_nonneg (P0 φ 16 j) (fr.nonneg j)).trans ?_) e0))
    have b := prod_fall (φ := φ) (s := 16) (σ := 1 + L.t) (g := g) h hv hk hD (by norm_num) (by linarith) (fun j => ⟨fr.nonneg j, by nlinarith [fr.nonneg j]⟩) hz
    rw [← exp_nat_mul, mul_neg]; exact b
  · by_cases good : Inside w
    swap
    · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun y => ?_) zero_le
      split_ifs with c
      · rw [← tsum_massOf s]; simp only [massOf_zero s _ (c ▸ good), tsum_zero, zero_mul]
      · rfl
    obtain ⟨fw, cw⟩ := fr.widen t0.le
    have G := size_pos' A
    have g1 (j) : g j * (1 + L.t * g j) ≤ (1 + L.t) * g j := by nlinarith [fr.nonneg j, v0 j, mul_nonneg t0.le (mul_nonneg (fr.nonneg j) (v0 j).le)]
    have b := coset_weight fw (w := omega L) (fun S' hS => s.smooth S' (by
        have := hS.add ((show (Proof.wide P * (Proof.wide P)ᵀ).PosSemidef by simpa using posSemidef_self_mul_conjTranspose (Proof.wide P)).smul (show 0 ≤ omega L * L.t by nlinarith [o.1]))
        rwa [f.less_const, neg_smul, sub_neg_eq_add, smul_add, smul_smul, ← sub_sub, sub_add_cancel] at this))
      (by linarith [o.2]) (P0 φ 16) (fun j => room h0 h1 (by norm_num) (by norm_num) (fw.nonneg j) ((g1 j).trans (by nlinarith [v0 j])) j)
      (fun j => slope L P U j / τ + g j * (Uᵀ *ᵥ P.key.ofLp) j) 0 w
    have nm (y : Coef) (hy : image A (parts y) = w) : nonceMass L.t A P (spherical (chiLaw 257)) y ≤
        .ofReal ((1 - 2⁻¹ ^ 110) * ((images A).share * Prem.kept A))⁻¹ * .ofReal (JointTest.normal (less P.cov (Proof.wide P * U) fun _ => -L.t) fun i => y i) := by
      have mix := normal_mix s.honest.2.1 (√(1 + L.t) • Proof.wide P) fun i => (y i : ℝ)
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_self_sqrt p.le, add_smul, one_smul, ← add_assoc, noise_add, ← sub_neg_eq_add P.cov, ← neg_smul,
        ← f.less_const] at mix
      rw [← mix, nonceMass, spherical_chi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [nonceLaw_apply s.honest.2.1 s.honest.2.2 η1, if_pos ((mem_good A _).2 (by rw [images_image, hy]; exact good)), mul_comm, WithLp.ofLp_smul, mulVec_smul, smul_mulVec]
      exact mul_le_mul_left (inv_over_mem s.honest.2.2 η1 s.honest.2.2.2.1 _).2 _
    refine le_trans ?_ ((mul_le_mul_right b (.ofReal ((1 - 2⁻¹ ^ 110) * ((images A).share * Prem.kept A))⁻¹)).trans ?_)
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun y => ?_
      split_ifs with c
      · refine (mul_le_mul_left (nm y c) _).trans_eq ?_
        have e (j) : centre P U y j = g j * (Uᵀ *ᵥ P.key.ofLp) j + coords P.cov (Proof.wide P * U) (fun i => y i) j := by
          have := fr.coords_sub (fun i => y i + P.shift i) (Uᵀ *ᵥ P.key.ofLp) j
          rw [f.wide_key s, show (fun i => (y i : ℝ) + P.shift i) - P.shift.ofLp = fun i => (y i : ℝ) from funext fun i => add_sub_cancel_right ..] at this
          rw [this, centre]; ring
        simp only [mul_assoc, ← ENNReal.ofReal_mul (normal_nonneg ..), pw, Pi.zero_apply, sub_zero, cw, e, add_assoc]
      · exact zero_le
    · have η0 := sub_pos.2 η1
      rw [inside_good A good, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have c := (drop fun j => mul_nonneg (P0 φ 16 j) (fw.nonneg j)).trans (prod_fall (φ := φ) (s := 16) (σ := 1 + L.t) (g := fun j => g j * (1 + L.t * g j))
        (z := fun j => slope L P U j / τ + g j * (Uᵀ *ᵥ P.key.ofLp) j) h hv hk hD (by norm_num) (by linarith)
        (fun j => ⟨fw.nonneg j, by rw [sub_sub_cancel]; exact g1 j⟩) fun j => by
          have : L.t / (1 + L.t) * (slope L P U j / τ + g j * (Uᵀ *ᵥ P.key.ofLp) j) = slope L P U j * (1 + L.t * g j) := by rw [← hτ, slope, hτ]; field_simp
          rw [this, mul_pow]
          exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by nlinarith [fr.nonneg j])))
      rw [← exp_nat_mul, mul_neg]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity)).trans (le_of_eq ?_)
      rw [es, smoothFactor, Nat.cast_ofNat]; field_simp

end Glaze.Game.Joined.Rip
