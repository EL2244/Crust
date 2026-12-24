import Glaze.Counted.Proof.Ripple.Numbers
-- Parts of `Glaze.Joined.Proof.Ripple` that read the table, copied for the rows 171 to 178.
/-! # Moments of the ripple, up to the order 48 -/
noncomputable section
namespace Glaze.Game.Joined.Rip.Few
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Matrix
open Common.Lattice (form)
attribute [local irreducible] images
variable {L : Line} {A : Mat} {P : Signs} {U : Matrix (Fin 257) (Fin 257) ℝ} {g : Fin 257 → ℝ}

theorem framed_le (f : Framed P U g) (h : L ∈ lines) (s : Signer L A P) (j : Fin 257) : g j ≤ 1 - omega L := by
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
/-- The moments of order `m`. -/
def High (L : Line) (A : Mat) (P : Signs) (E : ℝ → Coef → ℝ) (m : ℕ) : Prop := ∀ φ w, 0 ≤ φ → φ ≤ freq 128 →
  mean (onCoset (images A) P w) (fun y => .ofReal (E φ y ^ m)) ≤ .ofReal (es * exp (-expo L (m * (1 + L.t)) φ) ^ m) ∧
    (∑' y, if image A (parts y) = w then nonceMass L.t A P (spherical (chiLaw 257)) y * .ofReal (E φ y ^ m) else 0) ≤ inside w * .ofReal (es * exp (-expo L (m * (1 + L.t)) φ) ^ m)
theorem exists_wave (h : L ∈ lines) (s : Signer L A P) : ∃ ν F E, Wave L A P ν F E ∧ High L A P E 48 := by
  obtain ⟨U, g, u1, u2, fr⟩ := exists_frame s.honest.1.1 (Proof.wide P)
  have f : Framed P U g := ⟨u1, u2, fr⟩
  have o := (lineFacts h).omega; have tm := (lineFacts h).t
  have t0 : 0 < L.t := by linarith [tm.1]
  have p : 0 < 1 + L.t := by linarith
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  have hv (j) : omega L ≤ 1 - g j ∧ 1 - g j ≤ 1 := ⟨by linarith [framed_le f h s j], by linarith [fr.nonneg j]⟩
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
  have room {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) {m x : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 48) (x0 : 0 ≤ x) (x1 : x ≤ 1 + L.t) (j) : (1 + prec L m φ (1 - g j) * x) * omega L ≤ 1 := by
    obtain ⟨a, b⟩ := prec_mem (L := L) (φ := φ) m0 (v0 j).le
    have r := sqrt_nonneg (bee L φ)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith [o.1])) (narrow h h0 h1).le
    have := mul_le_mul (b.trans (show _ ≤ 24 * √(bee L φ) by nlinarith)) x1 x0 (by positivity)
    linarith
  have inv1 {x : ℝ} (x0 : 0 ≤ x) : (√(1 + x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith))
  have sh := s.honest.2.2.1
  -- The moments on a coset, under `𝒬`.
  have onQ {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) (w) (m : ℕ) (m1 : (m : ℝ) ≤ 48) {C : ℝ} (C0 : 0 ≤ C) : mean (onCoset (images A) P w) (fun y => .ofReal (C * E φ y ^ m)) ≤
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
  have high (m : ℕ) (m0 : (2 : ℝ) ≤ m) (m1 : (m : ℝ) ≤ 48) : High L A P E m := by
    refine fun φ w h0 h1 => ⟨?_, ?_⟩
    · have := onQ h0 h1 w m m1 zero_le_one
      simp only [one_mul] at this
      refine this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((drop fun j => mul_nonneg (P0 φ m j) (fr.nonneg j)).trans ?_) e0))
      have b := prod_fall (φ := φ) (s := m) (σ := 1 + L.t) (g := g) h hv hk hD m0 (by linarith) (fun j => ⟨fr.nonneg j, by nlinarith [fr.nonneg j]⟩) hz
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
        (by linarith [o.2]) (P0 φ m) (fun j => room h0 h1 m.cast_nonneg m1 (fw.nonneg j) ((g1 j).trans (by nlinarith [v0 j])) j)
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
        have c := (drop fun j => mul_nonneg (P0 φ m j) (fw.nonneg j)).trans (prod_fall (φ := φ) (s := m) (σ := 1 + L.t) (g := fun j => g j * (1 + L.t * g j))
          (z := fun j => slope L P U j / τ + g j * (Uᵀ *ᵥ P.key.ofLp) j) h hv hk hD m0 (by linarith)
          (fun j => ⟨fw.nonneg j, by rw [sub_sub_cancel]; exact g1 j⟩) fun j => by
            have : L.t / (1 + L.t) * (slope L P U j / τ + g j * (Uᵀ *ᵥ P.key.ofLp) j) = slope L P U j * (1 + L.t * g j) := by rw [← hτ, slope, hτ]; field_simp
            rw [this, mul_pow]
            exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by nlinarith [fr.nonneg j])))
        rw [← exp_nat_mul, mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity)).trans (le_of_eq ?_)
        rw [es, smoothFactor]; field_simp
  refine ⟨hidden L P U g, F, E, ⟨fun y => (Measure.isProbabilityMeasure_map_iff (measurable_quad ..).aemeasurable).2 inferInstance, fun y n hy => ?_, fun φ y => ?_, fun φ φ' y h0 h1 => ?_,
    fun φ w h0 h1 => ⟨?_, ?_⟩, high 16 (by norm_num) (by norm_num)⟩, high 48 (by norm_num) (by norm_num)⟩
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

end Glaze.Game.Joined.Rip.Few
